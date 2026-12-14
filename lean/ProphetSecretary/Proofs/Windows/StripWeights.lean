module

public import ProphetSecretary.Proofs.Windows.StripWeightsGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sufficient finite ordinate inequalities for the window weights. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Sharp.Windows.Strip.WeightsMesh
open StripDP

/-- The correction uses 22 equal cells, independently of the size of the weight grid. -/
def chargeGrid (a : Test) : Test := {a with m := 22}

structure Shape (a : Test) (W χ ω : ℕ → ℝ) : Prop where
  L : Affine a a.p.L
  U : Affine a a.p.U
  ell : Affine (chargeGrid a) a.p.ℓ
  weight : Constant a a.p.W W
  ratio : Constant a a.p.χ χ
  cost : Constant a a.p.ω ω
  last : a.p.W 1 = W (a.m-1) ∧ a.p.χ 1 = χ (a.m-1) ∧ a.p.ω 1 = ω (a.m-1)
  meas : Measurable a.p.W ∧ Measurable a.p.χ ∧ Measurable a.p.ω

structure Checks (a : Test) (W χ ω : ℕ → ℝ) : Prop where
  size : 0 < a.m
  rate : a.g ∈ Icc (0:ℝ) 1
  L : ∀ i < a.m, a.p.L (a.t (i+1)) ≤ a.p.L (a.t i)
  U : ∀ i < a.m, a.p.U (a.t (i+1)) ≤ a.p.U (a.t i)
  nn : ∀ i < a.m, 0 ≤ a.p.L (a.t (i+1)) ∧ 0 ≤ a.p.U (a.t (i+1))
  cap : ∀ i < a.m, χ i ∈ unit ∧
    W i ∈ Icc 0 ((1-χ i)*a.p.L (a.t (i+1))*a.p.U (a.t (i+1))) ∧ 0 ≤ ω i
  slope : ∀ j < 22, ∀ i, j*a.m/22 ≤ i → i ≤ ((j+1)*a.m-1)/22 →
    0 ≤ W i + 22*(a.p.ℓ ((chargeGrid a).t (j+1))-a.p.ℓ ((chargeGrid a).t j))
  bound : ∀ j < a.m, ∀ k, ⌊(j:ℝ)*(1-a.g)⌋₊ ≤ k → k ≤ j → ω j ≤ a.t k * W k

variable {a : Test} {W χ ω : ℕ → ℝ} {i : ℕ} {x : ℝ}

theorem Shape.pick (h : Shape a W χ ω) (hm : 0 < a.m) (hx : x ∈ unit) :
    ∃ i < a.m, x ∈ Icc (a.t i) (a.t (i+1)) ∧
      a.p.W x = W i ∧ a.p.χ x = χ i ∧ a.p.ω x = ω i := by
  obtain ⟨i,hi,hu,he⟩ := cell hm hx
  refine ⟨i,hi,hu,?_⟩
  rcases he with he | ⟨rfl,rfl⟩
  · have hc : x ∈ Ico (a.t i) (a.t (i+1)) := ⟨hu.1,he⟩
    exact ⟨h.weight i hi _ hc,h.ratio i hi _ hc,h.cost i hi _ hc⟩
  · exact h.last

theorem Shape.baseMesh (h : Shape a W χ ω) : BaseCost.Mesh a W χ :=
  ⟨h.U,h.L,fun i hi _ hy =>
    ⟨h.weight i hi _ (Ioo_subset_Ico_self hy),h.ratio i hi _ (Ioo_subset_Ico_self hy)⟩⟩

theorem Shape.H (h : Shape a W χ ω) (hm : 0 < a.m) (hi : i < a.m)
    (hx : x ∈ Icc (a.t i) (a.t (i+1))) :
    a.p.H x = a.p.H (a.t i) + (x-a.t i)*W i := by
  have hc : EqOn a.p.W (fun _ => W i) (Ioo (a.t i) x) :=
    fun _ hy => h.weight i hi _ ⟨hy.1.le,hy.2.trans_le hx.2⟩
  have hwi : IntervalIntegrable a.p.W volume (a.t i) x := by
    refine (intervalIntegrable_const (c:=W i)).congr_uIoo ?_
    rw [uIoo_of_le hx.1]
    exact hc.symm
  have hint : IntervalIntegrable a.p.W volume 0 (a.t i) := by
    rw [← node_zero a]
    refine IntervalIntegrable.trans_iterate (a:=a.t) (fun k hk => ?_)
    refine (intervalIntegrable_const (c:=W k)).congr_uIoo ?_
    rw [uIoo_of_le ((node_mono hm).monotone (Nat.le_succ k))]
    exact fun _ hy => (h.weight k (hk.trans hi) _ (Ioo_subset_Ico_self hy)).symm
  rw [Weights.H,Weights.H,← intervalIntegral.integral_add_adjacent_intervals hint hwi,
    intervalIntegral.integral_congr_Ioo_of_le hx.1 hc,intervalIntegral.integral_const,smul_eq_mul]

theorem Shape.mesh (h : Shape a W χ ω) (hm : 0 < a.m) : Kernel.Mesh a := by
  refine ⟨h.L,?_⟩
  intro i hi z hz
  have ht := (node_mono hm).monotone (Nat.le_succ i)
  have he : a.t (i+1) ∈ Icc (a.t i) (a.t (i+1)) := ⟨ht,le_rfl⟩
  rw [h.H hm hi (line_mem (left_mem_Icc.mpr ht) he hz),h.H hm hi he]
  unfold line
  ring

private theorem charge_size (a : Test) : 0 < (chargeGrid a).m := by change 0 < (22:ℕ); decide

/-- Subdivide a closed interval at all interior grid nodes. -/
private theorem mono_subdivide {b : Test} (hb : 0 < b.m) {l r : ℝ} {f : Fn}
    (hl : 0 ≤ l) (hr : r ≤ 1)
    (h : ∀ j < b.m, ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x < y →
      b.t j ≤ x → y ≤ b.t (j+1) → f x ≤ f y) :
    MonotoneOn f (Icc l r) := by
  have aux (n : ℕ) (hn : n ≤ b.m) :
      ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x ≤ y → y ≤ b.t n → f x ≤ f y := by
    induction n with
    | zero =>
      intro x hx y _ hxy hy
      rw [node_zero] at hy
      exact (congrArg f (hxy.antisymm (hy.trans (hl.trans hx.1)))).le
    | succ j ih =>
      intro x hx y hy hxy hu
      rcases hxy.eq_or_lt with rfl | hxy
      · exact le_rfl
      rcases le_or_gt y (b.t j) with hy' | hy'
      · exact ih (by omega) x hx y hy hxy.le hy'
      rcases le_or_gt (b.t j) x with hx' | hx'
      · exact h j hn x hx y hy hxy hx' hu
      have ht : b.t j ∈ Icc l r := ⟨hx.1.trans hx'.le,hy'.le.trans hy.2⟩
      exact (ih (by omega) x hx _ ht hx'.le le_rfl).trans
        (h j hn _ ht y hy hy' le_rfl hu)
  exact fun x hx y hy hxy =>
    aux b.m le_rfl x hx y hy hxy ((hy.2.trans hr).trans_eq (node_end hb).symm)

/-- These inclusive integer limits are exactly the loop bounds of Charge::finish. -/
theorem overlap {j : ℕ} (hm : 0 < a.m)
    (hl : (chargeGrid a).t j < a.t (i+1)) (hr : a.t i < (chargeGrid a).t (j+1)) :
    j*a.m/22 ≤ i ∧ i ≤ ((j+1)*a.m-1)/22 := by
  have hp : (0:ℝ) < a.m := Nat.cast_pos.mpr hm
  have hq : (0:ℝ) < ((22:ℕ):ℝ) := Nat.cast_pos.mpr (by decide)
  have h₁ : (j:ℝ)*a.m < ((i+1:ℕ):ℝ)*((22:ℕ):ℝ) := (div_lt_div_iff₀ hq hp).mp hl
  have h₂ : (i:ℝ)*((22:ℕ):ℝ) < ((j+1:ℕ):ℝ)*a.m := (div_lt_div_iff₀ hp hq).mp hr
  refine ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide)).mpr ?_),
    (Nat.le_div_iff_mul_le (by decide)).mpr (Nat.le_sub_one_of_lt ?_)⟩
  · exact_mod_cast h₁
  · exact_mod_cast h₂

theorem Shape.Z_mono (h : Shape a W χ ω) (hc : Checks a W χ ω) :
    MonotoneOn a.p.Z unit := by
  refine monotone_of_cells hc.size ?_
  intro i hi
  have hl := (node_zero a).ge.trans ((node_mono hc.size).monotone (Nat.zero_le i))
  have hr := ((node_mono hc.size).monotone hi).trans_eq (node_end hc.size)
  refine mono_subdivide (charge_size a) hl hr ?_
  intro j hj x hx y hy hxy hx' hy'
  obtain ⟨h₁,h₂⟩ := overlap hc.size (hx'.trans_lt (hxy.trans_le hy.2))
    (hx.1.trans_lt (hxy.trans_le hy'))
  rw [Weights.Z,Weights.Z,h.H hc.size hi hx,h.H hc.size hi hy,
    h.ell.at_node (charge_size a) hj (x:=x) ⟨hx',hxy.le.trans hy'⟩,
    h.ell.at_node (charge_size a) hj (x:=y) ⟨hx'.trans hxy.le,hy'⟩]
  rw [show (chargeGrid a).m = 22 from rfl, Nat.cast_ofNat]
  linarith only [mul_nonneg (sub_nonneg.mpr hxy.le) (hc.slope j hj i h₁ h₂)]

theorem valid (h : Shape a W χ ω) (hc : Checks a W χ ω) : a.p.valid a.g := by
  have hL := h.L.anti hc.size hc.L
  have hU := h.U.anti hc.size hc.U
  refine ⟨h.L.linear hc.size,h.U.linear hc.size,hL,hU,h.weight.steps hc.size h.meas.1,
    h.ratio.steps hc.size h.meas.2.1,h.ell.linear (charge_size a),h.Z_mono hc,h.meas.2.2,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hx',hw,hr,ho⟩ := h.pick hc.size hx
    obtain ⟨hr',⟨hw',hb⟩,ho'⟩ := hc.cap i hi
    have hu : a.t (i+1) ∈ unit := ⟨hx.1.trans hx'.2,
      ((node_mono hc.size).monotone hi).trans_eq (node_end hc.size)⟩
    obtain ⟨hl,hu'⟩ := hc.nn i hi
    have hp := sub_nonneg.mpr hr'.2
    have hxl := hL hx hu hx'.2
    rw [hw,hr,ho]
    exact ⟨hr',⟨hw',hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hxl hp)
      (hU hx hu hx'.2) hu' (mul_nonneg hp (hl.trans hxl)))⟩,ho'⟩
  · intro x hx
    obtain ⟨j,hj,hx',_,_,ho⟩ := h.pick hc.size hx
    rw [← restrict_Ico_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
    have hn := sub_nonneg.mpr hc.rate.2
    have hy₀ := (mul_nonneg hn hx.1).trans hy.1
    let k := ⌊y*a.m⌋₊
    obtain ⟨hk,hy'⟩ := half_open hc.size (show y ∈ Ico (0:ℝ) 1 from ⟨hy₀,hy.2.trans_le hx.2⟩)
    have hp : (0:ℝ) < a.m := Nat.cast_pos.mpr hc.size
    have hkj : k ≤ j := Nat.le_of_lt_succ ((Nat.floor_lt (mul_nonneg hy₀ hp.le)).mpr
      ((lt_div_iff₀ hp).mp (hy.2.trans_le hx'.2)))
    have hjk : ⌊(j:ℝ)*(1-a.g)⌋₊ ≤ k := by
      refine Nat.floor_mono ?_
      have hn' : (j:ℝ) ≤ x*a.m := (div_le_iff₀ hp).mp hx'.1
      linarith only [mul_le_mul_of_nonneg_right hn' hn,mul_le_mul_of_nonneg_right hy.1 hp.le]
    rw [ho,h.weight k hk _ hy']
    exact (hc.bound j hj k hjk hkj).trans (mul_le_mul_of_nonneg_right hy'.1 (hc.cap k hk).2.1.1)

end Sharp.Windows.Strip.WeightsMesh
