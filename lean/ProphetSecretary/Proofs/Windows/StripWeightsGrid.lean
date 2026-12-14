module

public import ProphetSecretary.Proofs.Windows.StripMesh
public import ProphetSecretary.Proofs.Windows.StripBaseCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Regularity on the time mesh of a window test. The step functions
are constant on half-open cells. The linear interpolants agree on the
shared endpoints of closed cells. -/
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Sharp.Windows.Strip.WeightsMesh
open StripDP

variable {a : Test} {i j : ℕ} {f : Fn} {x y : ℝ} {w : ℕ → ℝ}

def Affine (a : Test) (f : Fn) :=
  ∀ i < a.m, ∀ z ∈ Icc (0:ℝ) 1,
    f (line z (a.t i) (a.t (i+1))) = line z (f (a.t i)) (f (a.t (i+1)))

def Constant (a : Test) (f : Fn) (w : ℕ → ℝ) :=
  ∀ i < a.m, ∀ x ∈ Ico (a.t i) (a.t (i+1)), f x = w i

theorem node_mono (hm : 0 < a.m) : StrictMono a.t := fun _ _ h =>
  div_lt_div_of_pos_right (by exact_mod_cast h) (by exact_mod_cast hm)

theorem node_end (hm : 0 < a.m) : a.t a.m = 1 :=
  div_self (Nat.cast_pos.mpr hm).ne'

theorem node_zero (a : Test) : a.t 0 = 0 := by simp [Test.t]

theorem half_open (hm : 0 < a.m) (hx : x ∈ Ico (0:ℝ) 1) :
    ⌊x*a.m⌋₊ < a.m ∧ x ∈ Ico (a.t ⌊x*a.m⌋₊) (a.t (⌊x*a.m⌋₊+1)) := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hm
  have hn := mul_nonneg hx.1 hp.le
  refine ⟨(Nat.floor_lt hn).mpr (by simpa using mul_lt_mul_of_pos_right hx.2 hp),?_,?_⟩
  · exact (div_le_iff₀ hp).mpr (Nat.floor_le hn)
  · rw [Test.t,lt_div_iff₀ hp,Nat.cast_succ]
    exact Nat.lt_floor_add_one _

theorem cell (hm : 0 < a.m) (hx : x ∈ unit) :
    ∃ i < a.m, x ∈ Icc (a.t i) (a.t (i+1)) ∧ (x < a.t (i+1) ∨ (x = 1 ∧ i = a.m-1)) := by
  rcases hx.2.eq_or_lt with he|hl
  · refine ⟨a.m-1,by omega,?_,Or.inr ⟨he,rfl⟩⟩
    rw [he,Nat.sub_add_cancel hm,← node_end hm]
    exact ⟨(node_mono hm).monotone (Nat.sub_le _ _),le_rfl⟩
  obtain ⟨hi,hj⟩ := half_open hm (show x ∈ Ico (0:ℝ) 1 from ⟨hx.1,hl⟩)
  exact ⟨_,hi,Ico_subset_Icc_self hj,Or.inl hj.2⟩

private theorem pieces (hm : 0 < a.m) {f : Fn} {step : Bool}
    (h : ∀ i < a.m, ∀ x ∈ Ico (a.t i) (a.t (i+1)), ∀ y ∈ Ico (a.t i) (a.t (i+1)),
      ∀ z ∈ unit, f (line z x y) = if step then f x else line z (f x) (f y)) :
    piecewise f step := by
  refine ⟨(Finset.range (a.m+1)).image a.t,?_⟩
  intro x hx y hy hxy hd
  let i := ⌊x*a.m⌋₊
  obtain ⟨hi,hx'⟩ := half_open hm (show x ∈ Ico (0:ℝ) 1 from ⟨hx.1,hxy.trans_le hy.2⟩)
  have he : y < a.t (i+1) := lt_of_not_ge fun he =>
    hd _ (Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by omega),rfl⟩) ⟨hx'.2.le,he⟩
  exact h i hi x hx' y ⟨hx'.1.trans hxy.le,he⟩

theorem line_mem {l r z : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hz : z ∈ unit) :
    line z x y ∈ Icc l r :=
  (convex_Icc l r) hx hy (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel _ _)

theorem Constant.steps (h : Constant a f w) (hm : 0 < a.m) (hf : Measurable f) :
    Windows.steps f := by
  refine ⟨pieces hm ?_,hf⟩
  intro i hi x hx y hy z hz
  have hu : line z x y ∈ Ico (a.t i) (a.t (i+1)) :=
    (convex_Ico _ _) hx hy (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel _ _)
  exact (h i hi _ hu).trans (h i hi _ hx).symm

theorem Affine.at_node (h : Affine a f) (hm : 0 < a.m) (hi : i < a.m)
    (hx : x ∈ Icc (a.t i) (a.t (i+1))) :
    f x = f (a.t i)+(x-a.t i)*(a.m*(f (a.t (i+1))-f (a.t i))) := by
  let z := (x-a.t i)*a.m
  have hp : (0:ℝ) < a.m := by exact_mod_cast hm
  have hw : (a.t (i+1)-a.t i)*(a.m:ℝ) = 1 := by
    unfold Test.t; push_cast; field_simp; ring
  have hz : z ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg (sub_nonneg.mpr hx.1) hp.le,
    (mul_le_mul_of_nonneg_right (sub_le_sub hx.2 le_rfl) hp.le).trans_eq hw⟩
  have he : line z (a.t i) (a.t (i+1)) = x := by
    unfold line z
    linarith only [congrArg (· * (x-a.t i)) hw]
  have hf := h i hi z hz
  rw [he] at hf
  rw [hf]
  unfold line z
  ring

theorem Affine.linear (h : Affine a f) (hm : 0 < a.m) : Windows.linear f := by
  constructor
  · have aux (n : ℕ) (hn : n ≤ a.m) : ContinuousOn f (Icc 0 (a.t n)) := by
      induction n with
      | zero => rw [node_zero,Icc_self]; exact continuousOn_singleton (f:=f) _
      | succ i ih =>
        have h₀ : 0 ≤ a.t i := (node_zero a).ge.trans ((node_mono hm).monotone (Nat.zero_le _))
        rw [← Icc_union_Icc_eq_Icc h₀ ((node_mono hm).monotone (Nat.le_succ i))]
        refine (ih (by omega)).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
        exact (continuous_const.add ((continuous_id'.sub continuous_const).mul
          continuous_const)).continuousOn.congr fun _ hx => h.at_node hm hn hx
    simpa only [node_end hm,unit] using aux a.m le_rfl
  · refine pieces hm ?_
    intro i hi x hx y hy z hz
    have hu := line_mem (Ico_subset_Icc_self hx) (Ico_subset_Icc_self hy) hz
    rw [h.at_node hm hi hu,h.at_node hm hi (Ico_subset_Icc_self hx),
      h.at_node hm hi (Ico_subset_Icc_self hy)]
    simp only [Bool.false_eq_true,ite_false,line]
    ring

theorem monotone_of_cells (hm : 0 < a.m)
    (h : ∀ i < a.m, MonotoneOn f (Icc (a.t i) (a.t (i+1)))) : MonotoneOn f unit := by
  have aux (n : ℕ) (hn : n ≤ a.m) : MonotoneOn f (Icc 0 (a.t n)) := by
    induction n with
    | zero =>
      rw [node_zero,Icc_self]
      intro x hx y hy _
      rw [mem_singleton_iff.mp hx,mem_singleton_iff.mp hy]
    | succ i ih =>
      have h₀ : 0 ≤ a.t i := (node_zero a).ge.trans ((node_mono hm).monotone (Nat.zero_le _))
      have h₁ := (node_mono hm).monotone (Nat.le_succ i)
      intro x hx y hy hxy
      rcases le_total y (a.t i) with hy'|hy'
      · exact ih (by omega) ⟨hx.1,hxy.trans hy'⟩ ⟨hy.1,hy'⟩ hxy
      rcases le_total (a.t i) x with hx'|hx'
      · exact h i hn ⟨hx',hx.2⟩ ⟨hy',hy.2⟩ hxy
      exact (ih (by omega) ⟨hx.1,hx'⟩ ⟨h₀,le_rfl⟩ hx').trans
        (h i hn ⟨le_rfl,h₁⟩ ⟨hy',hy.2⟩ hy')
  simpa only [node_end hm,unit] using aux a.m le_rfl

theorem Affine.anti (h : Affine a f) (hm : 0 < a.m)
    (hd : ∀ i < a.m, f (a.t (i+1)) ≤ f (a.t i)) : AntitoneOn f unit := by
  have he : MonotoneOn (fun x => -f x) unit := by
    refine monotone_of_cells hm ?_
    intro i hi x hx y hy hxy
    dsimp only
    rw [h.at_node hm hi hx,h.at_node hm hi hy]
    linarith only [mul_nonneg (sub_nonneg.mpr hxy)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) a.m) (sub_nonneg.mpr (hd i hi)))]
  exact fun _ hx _ hy hxy => neg_le_neg_iff.mp (he hx hy hxy)

end Sharp.Windows.Strip.WeightsMesh
