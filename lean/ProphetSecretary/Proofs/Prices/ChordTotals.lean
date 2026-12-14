module

public import ProphetSecretary.Proofs.Prices.ChordSum
import Mathlib.Tactic.Linarith

/-! Sum the lower bounds along each side of the price interval.
Any unused interval at the right of either sum contributes nonnegatively. -/

@[expose] public section
open Set MeasureTheory
namespace Sharp.Prices.Cert

variable {b : Box} {s : State} {u : Data}

private theorem sum_bound (hb : b.Contains u) (h : u.ranges)
    (p : ℕ × ℕ → ℕ) (hp : ∀ a b, p (addPair a b) = p a + p b)
    {f : ℝ → ℝ} (hf : ∀ x y, IntervalIntegrable f volume x y)
    (hn : ∀ v ≤ u.b, 0 ≤ f v)
    (hh : ∀ (right : Bool) (x y : ℕ), b.startX right ≤ x → x ≤ y → y ≤ b.stopX right →
      val (p (b.segment s right x y)) ≤
        ∫ v in b.offset u right + val x..b.offset u right + val y, f v) :
    val (p (b.sumPieces s)) ≤ ∫ v in u.d..u.b, f v := by
  have join (x y z : ℝ) (i j : ℕ) (hi : val i ≤ ∫ v in x..y, f v)
      (hj : val j ≤ ∫ v in y..z, f v) : val (i+j) ≤ ∫ v in x..z, f v :=
    (add_dn hi hj).trans (intervalIntegral.integral_add_adjacent_intervals (hf _ _) (hf _ _)).le
  have sub (r : Bool) (cuts : List ℕ) (x : ℕ)
      (hx : b.startX r ≤ x) (hx' : x ≤ b.stopX r) :
      val (p (b.sumFrom s r cuts x)) ≤
        ∫ v in b.offset u r + val x..b.offset u r + val (b.stopX r), f v := by
    induction cuts generalizing x with
    | nil => exact hh r x _ hx hx' le_rfl
    | cons y ys ih =>
      let z := max x (min y (b.stopX r))
      have hxz : x ≤ z := le_max_left _ _
      have hz : z ≤ b.stopX r := max_le hx' (min_le_right _ _)
      rw [Box.sumFrom,hp]
      exact join _ _ _ _ _ (hh r x z hx hxz hz) (ih z (hx.trans hxz) hz)
  have extend (r : Bool) {x y : ℝ} (hxy : b.startX r ≤ b.stopX r)
      (he : b.offset u r + val (b.startX r) = x)
      (hy : b.offset u r + val (b.stopX r) ≤ y) (hy' : y ≤ u.b) :
      val (p (b.subtotal s r)) ≤ ∫ v in x..y, f v := by
    have hs := sub r (b.cuts s r) _ le_rfl hxy
    rw [he] at hs
    have ht := intervalIntegral.integral_nonneg (μ:=volume) hy
      (f:=f) (fun v hv => hn v (hv.2.trans hy'))
    exact hs.trans ((le_add_of_nonneg_right ht).trans
      (intervalIntegral.integral_add_adjacent_intervals (hf _ _) (hf _ _)).le)
  rw [Box.sumPieces,hp]
  refine join _ u.a _ _ _ (extend false ?_ ?_ ?_ h.ab.le) (extend true ?_ ?_ ?_ le_rfl)
  · exact Nat.le_add_right b.d b.g
  · simp [Box.offset,Box.startX]
  · simp only [Box.offset,Box.stopX,ite_false,Bool.false_eq_true,Box.a,val_add]
    linarith only [hb.g.1]
  · exact Nat.le_add_right b.a b.h
  · simp [Box.offset,Box.startX]
  · simp only [Box.offset,Box.stopX,ite_true,Box.low,val_add]
    linarith only [hb.h.1]

theorem State.Bounds.advance_aux (hs : s.Bounds u) (hb : b.Contains u)
    (h : u.ranges) (hc : u.scalars) (hd : u.densities)
    (hh : ∀ (right : Bool) (x y : ℕ), b.startX right ≤ x → x ≤ y → y ≤ b.stopX right →
      val (b.segment s right x y).1 ≤
        (∫ v in b.offset u right + val x..b.offset u right + val y, u.density u.σ v) ∧
      val (b.segment s right x y).2 ≤
        (∫ v in b.offset u right + val x..b.offset u right + val y, (u.b-v)*u.density u.σ v)) :
    (b.advance s).Bounds u := by
  have hf := Data.density_integrable h hc
  have hn := fun v => (Data.density_bounds h hc v).1
  have hi (x y : ℝ) : IntervalIntegrable (fun v => (u.b-v)*u.density u.σ v) volume x y :=
    (hf x y).continuousOn_mul (by fun_prop)
  have hg := hd u.σ u.σ_lowerTime
  have hm := (sum_bound hb h Prod.fst (fun _ _ => rfl) hf (fun v _ => hn v)
    (fun r x y h₁ h₂ h₃ => (hh r x y h₁ h₂ h₃).1)).trans hg.1
  have hj := (sum_bound hb h Prod.snd (fun _ _ => rfl) hi
    (fun v hv => mul_nonneg (sub_nonneg.mpr hv) (hn v))
    (fun r x y h₁ h₂ h₃ => (hh r x y h₁ h₂ h₃).2)).trans hg.2.1
  let a := b.sumPieces s
  let I := max s.area (max a.2 (dn b.tau (p2 a.1)/2))
  have ht := hb.tau h
  have hu := Data.density_update h hc ⟨nn _,hm⟩ (max_le hs.I hj)
    ⟨ht.1.le,ht.2⟩ hb.h.2
  have hI : val I ≤ max (max (val s.area) (val a.2)) (val b.tau * (val a.1)^2/2) := by
    unfold I
    rw [val_max,val_max,← max_assoc]
    exact max_le_max le_rfl (fl2 (dn_of le_rfl (p2_le _)))
  refine ⟨?_,hI.trans hu.1,hs.M,hs.V,hs.K⟩
  change val (max s.r (lo (max a.1 (lo I b.H)) c)) ≤ u.r
  rw [val_max]
  refine max_le hs.r (le_trans ?_ hu.2.2.2)
  refine lo_of ?_ val_c.ge (by norm_num [high])
  rw [val_max]
  exact max_le_max le_rfl (lo_of hI le_rfl ((sub_pos.mpr h.ab).trans_le hb.h.2))

end Sharp.Prices.Cert
