module

public import ProphetSecretary.Proofs.Windows.StripQuadratureCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quadrature for the constant prefix of the distinguished label.
The sums are written as one term per cell, so internal nodes occur twice
in the trapezoid sum. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.Windows.StripDP.Prefix
open Single

variable {a : Test} {i j k : ℕ}

def mid (a : Test) (k : ℕ) := (a.t k + a.t (k+1))/2

theorem mid_H (hm : Kernel.Mesh a) (hk : k < a.m) :
    a.p.H (mid a k) = (a.p.H (a.t k)+a.p.H (a.t (k+1)))/2 := by
  have he := hm.H k hk (1/2) ⟨by norm_num,by norm_num⟩
  rw [show mid a k = line (1/2) (a.t k) (a.t (k+1)) by unfold mid line; ring,he]
  unfold line
  ring

theorem mid_zeta (ha : a.valid) (hm : Kernel.Mesh a) (hi : i ≤ a.m) (hk : k < i) :
    ζ a.p.L 1 (a.t i) (mid a k) =
      (ζ a.p.L 1 (a.t i) (a.t k)+ζ a.p.L 1 (a.t i) (a.t (k+1)))/2 +
        (a.p.L (a.t k)-a.p.L (a.t (k+1)))/(8*a.m) := by
  have v : Grid.Valid a := ⟨ha⟩
  let x := a.t k
  let y := a.t (k+1)
  let m := mid a k
  have hxy : x < y := v.t_mono (Nat.lt_succ_self k)
  have hxy' : y ≤ a.t i := v.t_mono.monotone hk
  have hx : 0 ≤ x := (v.t_unit (hk.le.trans hi)).1
  have hh : m = (x+y)/2 := rfl
  have hx' : x ≤ m := by linarith
  have hy' : m ≤ y := by linarith
  let d := (a.p.L y-a.p.L x)/(y-x)
  have hd : d*(y-x) = a.p.L y-a.p.L x := div_mul_cancel₀ _ (sub_pos.mpr hxy).ne'
  let Z := ζ a.p.L 1 (a.t i)
  have hy (t : ℝ) (ht : t ∈ Icc x y) :
      Z t = Z x+(t-x)*(a.p.L x+d*((x+t)/2-x)) := by
    have hc : ContinuousOn a.p.L (Icc x (a.t i)) :=
      v.hp.1.1.mono (Icc_subset_Icc hx (v.t_unit hi).2)
    have hti := ht.2.trans hxy'
    have h := intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono (Icc_subset_Icc le_rfl hti)).intervalIntegrable_of_Icc (μ := volume) ht.1)
      ((hc.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc hti)
    have he : (∫ u in x..t, a.p.L u) = (t-x)*(a.p.L x+d*((x+t)/2-x)) := by
      rw [← int_line]
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le ht.1]
      exact fun _ hu => affine_line hxy (hm.L k (hk.trans_le hi)) ⟨hu.1,hu.2.trans ht.2⟩
    unfold Z ζ
    linarith only [h,he]
  have hw : (a.p.L x-a.p.L y)/(8*a.m) = (a.p.L x-a.p.L y)*(y-x)/8 := by
    rw [show y-x = 1/a.m from v.width k]
    ring
  change Z m = (Z x+Z y)/2+(a.p.L x-a.p.L y)/(8*a.m)
  rw [hy m ⟨hx',hy'⟩,hy y ⟨hxy.le,le_rfl⟩,hh,hw]
  linarith only [congrArg (· * (y-x)) hd]

theorem quotient_bounds (ha : a.valid) (hi : i ≤ a.m) (hz : 0 < ζ a.p.L 1 (a.t i) 0)
    {F : Fn} (hc : ContinuousOn F (Icc 0 (a.t i)))
    (hn : ∀ t ∈ Icc 0 (a.t i), 0 ≤ F t) (hd : AntitoneOn F (Icc 0 (a.t i)))
    (hf : ∀ k < i, ∀ z ∈ Icc (0:ℝ) 1,
      F (line z (a.t k) (a.t (k+1))) = line z (F (a.t k)) (F (a.t (k+1)))) :
    let f := fun t => F t/ζ a.p.L 1 (a.t i) t
    (∑ k ∈ Finset.range i, f (mid a k))/a.m ≤ (∫ t in (0:ℝ)..a.t i, f t) ∧
    (∫ t in (0:ℝ)..a.t i, f t) ≤
      (∑ k ∈ Finset.range i, (f (a.t k)+f (a.t (k+1)))/2)/a.m := by
  intro f
  have v : Grid.Valid a := ⟨ha⟩
  have hl := v.t_unit hi
  have hpos : ∀ t ∈ Icc 0 (a.t i), 0 < ζ a.p.L 1 (a.t i) t :=
    fun t ht => hz.trans_le (zeta_mono v.hp.1.1 (fun _ hu => (v.L hu).le) zero_le_one hl
      (left_mem_Icc.mpr hl.1) ht ht.1)
  have hc' : ContinuousOn f (Icc 0 (a.t i)) :=
    hc.div (zeta_cont v.hp.1.1 1 hl) (fun _ ht => (hpos _ ht).ne')
  have sub (k) (hk : k < i) : Icc (a.t k) (a.t (k+1)) ⊆ Icc 0 (a.t i) :=
    Icc_subset_Icc (v.t_unit (hk.le.trans hi)).1 (v.t_mono.monotone hk)
  have h (k) (hk : k < i) :
      f (mid a k)/a.m ≤ (∫ t in a.t k..a.t (k+1), f t) ∧
      (∫ t in a.t k..a.t (k+1), f t) ≤ (f (a.t k)+f (a.t (k+1)))/2/a.m := by
    have hxy := v.t_mono (Nat.lt_succ_self k)
    have hi' := sub k hk
    have hu := hd (hi' (left_mem_Icc.mpr hxy.le)) (hi' (right_mem_Icc.mpr hxy.le)) hxy.le
    have he := quotient_estimates v hl hz hxy (v.t_unit (hk.le.trans hi)).1
      (v.t_mono.monotone hk) (hc.mono hi') (fun _ ht => hn _ (hi' ht))
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr hxy.le))
      (fun _ ht => affine_line hxy (hf k hk) ht)
    rw [v.width k] at he
    simp only [one_div,inv_mul_eq_div] at he
    exact he
  have he := intervalIntegral.sum_integral_adjacent_intervals
    (a := a.t) (n := i) (μ := volume) (fun k hk =>
      (hc'.mono (sub k hk)).intervalIntegrable_of_Icc (v.t_mono (Nat.lt_succ_self k)).le)
  rw [Grid.t_zero] at he
  rw [← he, Finset.sum_div, Finset.sum_div]
  exact ⟨Finset.sum_le_sum fun k hk => (h k (Finset.mem_range.mp hk)).1,
    Finset.sum_le_sum fun k hk => (h k (Finset.mem_range.mp hk)).2⟩

theorem theta_bounds (ha : a.valid) (hi : i ≤ a.m) (hz : 0 < ζ a.p.L 1 (a.t i) 0) :
    (∑ k ∈ Finset.range i, 1/ζ a.p.L 1 (a.t i) (mid a k))/a.m ≤ Star.theta a.p.L (a.t i) ∧
    Star.theta a.p.L (a.t i) ≤ (∑ k ∈ Finset.range i,
      (1/ζ a.p.L 1 (a.t i) (a.t k)+1/ζ a.p.L 1 (a.t i) (a.t (k+1)))/2)/a.m :=
  quotient_bounds ha hi hz (F := fun _ => 1) continuousOn_const (fun _ _ => zero_le_one)
    (fun _ _ _ _ _ => le_rfl) (by intros; unfold line; ring)

theorem loss_bound (ha : a.valid) (hm : Kernel.Mesh a) (hi : i ≤ a.m)
    (hz : 0 < ζ a.p.L 1 (a.t i) 0) (hij : i ≤ j) (hj : j ≤ a.m) :
    (∑ k ∈ Finset.range i, (a.p.H (a.t j)-a.p.H (mid a k))/ζ a.p.L 1 (a.t i) (mid a k))/a.m ≤
    ∫ t in (0:ℝ)..a.t i, (a.p.H (a.t j)-a.p.H t)/ζ a.p.L 1 (a.t i) t := by
  have v : Grid.Valid a := ⟨ha⟩
  have hs : Icc 0 (a.t i) ⊆ unit := Icc_subset_Icc le_rfl (v.t_unit hi).2
  refine (quotient_bounds ha hi hz (F := fun t => a.p.H (a.t j)-a.p.H t)
    (continuousOn_const.sub ((H_cont v.hp).mono hs)) ?_ ?_ ?_).1
  · exact fun _ ht => sub_nonneg.mpr (H_mono v.hp (hs ht) (v.t_unit hj)
      (ht.2.trans (v.t_mono.monotone hij)))
  · exact fun _ hx _ hy hxy => sub_le_sub_left (H_mono v.hp (hs hx) (hs hy) hxy) _
  intro k hk z hz'
  rw [hm.H k (hk.trans_le hi) z hz']
  unfold line
  ring

end Sharp.Windows.StripDP.Prefix
