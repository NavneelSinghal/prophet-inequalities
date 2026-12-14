module

public import ProphetSecretary.Proofs.Fixed.DirectSweepData
import Mathlib.Tactic.Linarith

/-! Sorting the two prices per midpoint preserves the sum. Each price and
weight is rounded down before multiplying, and the sum of those integer
products is divided only once. -/

@[expose] public section
namespace Sharp.Fixed.Cert.Direct.Sweep
open IID.Middle DirectCheck Table

variable {l a t : ℤ} {ρ : Q} {r : ℝ} {m : ℕ}

private theorem gain_le {w y : Q} {W Y : ℝ}
    (hw : w.Holds W) (hn : 0 ≤ W) (hy : y.Holds Y) (x : ℤ) :
    Q.val (Probe.gain x ⟨y.lo,max 0 w.lo⟩) / (Q.scale : ℝ) ≤ W * pos (Y-Q.val x) := by
  have hm : Monotone (fun u : ℝ => u / (Q.scale : ℝ)) :=
    fun _ _ h => div_le_div_of_nonneg_right h Q.scale_pos.le
  simp only [Probe.gain,Q.val_max,Q.val_zero,hm.map_max,zero_div,Q.val_mul,val_sub]
  have hp : 0 ≤ pos (Y-Q.val x) := le_max_right _ _
  refine max_le (mul_nonneg hn hp) ?_
  exact (mul_le_mul_of_nonneg_left
    ((sub_le_sub hy.1 (le_refl (Q.val x))).trans (le_max_left _ _))
    (le_max_left 0 (Q.val w.lo))).trans
      (mul_le_mul_of_nonneg_right (max_le hn hw.1) hp)

private theorem tags_le (hr : ρ.Holds r) (ht : good l a ρ t = true)
    (hm : Q.val t ∈ Set.Icc (0:ℝ) 1) (x : ℤ) :
    Q.val ((((tags l a t).map (Tag.probe ρ)).map (Probe.gain x)).sum) / (Q.scale : ℝ) ≤
      Rank.integrand (Q.val l) (Q.val a) r (Q.val x) (Q.val t) := by
  simp only [good,Bool.and_eq_true] at ht
  have h := Q.exact_holds (Q.scale-t)
  rw [val_sub,Q.val_scale] at h
  have hw := (hr.neg.mul h).ex ht.2
  have he := (Real.exp_pos (-r*(1-Q.val t))).le
  have hu := gain_le (hw.mul (Q.exact_holds t)) (mul_nonneg he hm.1) (uBox_sound ht.1.1) x
  have hv := gain_le (hw.mul h) (mul_nonneg he (sub_nonneg.mpr hm.2)) (vBox_sound ht.1.2) x
  simp only [tags,first,second,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [Q.val_add,add_div,Rank.integrand,mul_add,← mul_assoc,← mul_assoc]
  exact add_le_add hu hv

private theorem sum_bound {f : ℕ → List Tag} {g : ℕ → ℝ} (m : ℕ) (x : ℤ)
    (h : ∀ i < m, Q.val ((((f i).map (Tag.probe ρ)).map (Probe.gain x)).sum) /
      (Q.scale : ℝ) ≤ g i) :
    Q.val (((((List.range m).flatMap f).map (Tag.probe ρ)).map (Probe.gain x)).sum) /
      (Q.scale : ℝ) ≤ ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.flatMap_append,List.map_append,List.map_append,
      List.sum_append,Q.val_add,add_div,Finset.sum_range_succ]
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      add_le_add (ih (fun i hi => h i (by omega))) (h m (Nat.lt_succ_self _))

theorem time_le (hm : 0 < m) (he : 2*(m:ℤ)*step m = Q.scale)
    (hr : ρ.Holds r) (ht : timeOK l a ρ m = true) (x : ℤ) :
    Q.val (total m (correctionTerm ρ) x
      ((((order l a m).map (Tag.probe ρ)).map (Probe.gain x)).sum)) ≤
      timeValue (Q.val l) (Q.val a) r (Q.val x) m := by
  obtain ⟨hc,hs⟩ := Bool.and_eq_true_iff.mp ht
  have h₁ := Q.exact_holds Q.scale
  rw [Q.val_scale] at h₁
  have hx := (cp_holds.mul (h₁.sub (hr.neg.ex hc))).mul (Q.exact_holds x)
  rw [total,Q.val_add,timeValue,mean]
  refine add_le_add ?_ hx.1
  have hd : 0 < Q.scale * (m:ℤ) :=
    mul_pos (Int.cast_pos.mp Q.scale_pos) (Int.natCast_pos.mpr hm)
  refine (Q.val_ediv_le hd).trans ?_
  rw [Int.cast_mul,Int.cast_natCast,div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hp : (order l a m).Perm
      ((List.range m).flatMap (fun i => tags l a (stamp m i))) :=
    order_perm l a m
  rw [((hp.map (Tag.probe ρ)).map (Probe.gain x)).sum_eq]
  apply sum_bound
  intro i hi
  rw [← stamp_eq hm he i]
  apply tags_le hr (List.all_eq_true.mp hs i (List.mem_range.mpr hi))
  rw [stamp_eq hm he,mid]
  have hl := node_mem zero_le_one hm hi.le
  have hu := node_mem zero_le_one hm hi
  constructor
  · exact div_nonneg (add_nonneg hl.1 hu.1) (by norm_num)
  · linarith only [hl.2,hu.2]

end Sharp.Fixed.Cert.Direct.Sweep
