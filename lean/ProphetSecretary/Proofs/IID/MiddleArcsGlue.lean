module

public import ProphetSecretary.Proofs.IID.MiddleArcsData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Glue two continuous functions of normalized time at rank l - δ. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Sharp.IID.Middle.Arcs

variable {l v d : ℝ} {f g : ℝ → ℝ}

def left (l v : ℝ) := v / (l-δ)
def right (l v : ℝ) := (v-(l-δ)) / δ
def glue (l : ℝ) (f g : ℝ → ℝ) (v : ℝ) :=
  if v ≤ l-δ then f (left l v) else g (right l v)

theorem left_map (hp : 0 < l-δ) :
    MapsTo (left l) (Icc 0 (l-δ)) (Icc 0 1) :=
  fun _ hv => ⟨div_nonneg hv.1 hp.le,(div_le_one hp).mpr hv.2⟩

theorem right_map (l : ℝ) : MapsTo (right l) (Icc (l-δ) l) (Icc 0 1) :=
  fun _ hv => ⟨div_nonneg (sub_nonneg.mpr hv.1) δ_pos.le,
    (div_le_one δ_pos).mpr (by linarith only [hv.2])⟩

theorem left_in (hp : 0 < l-δ) (hv : v ∈ Ioo 0 (l-δ)) :
    left l v ∈ Ioo 0 1 := ⟨div_pos hv.1 hp,(div_lt_one hp).mpr hv.2⟩

theorem right_in (hv : v ∈ Ioo (l-δ) l) : right l v ∈ Ioo 0 1 :=
  ⟨div_pos (sub_pos.mpr hv.1) δ_pos,(div_lt_one δ_pos).mpr (by linarith only [hv.2])⟩

theorem left_eq (hp : 0 < l-δ) (v : ℝ) : (l-δ)*left l v = v :=
  mul_div_cancel₀ _ hp.ne'

theorem right_eq (l v : ℝ) : l-δ+δ*right l v = v := by
  rw [right,mul_div_cancel₀ _ δ_pos.ne',add_sub_cancel]

theorem right_start (l : ℝ) : right l (l-δ) = 0 := by simp [right]
theorem right_end (l : ℝ) : right l l = 1 := by
  rw [right,sub_sub_cancel,div_self δ_pos.ne']

theorem glue_left (hv : v ≤ l-δ) (f g : ℝ → ℝ) : glue l f g v = f (left l v) :=
  ite_eq_left hv

theorem glue_right (hv : l-δ < v) (f g : ℝ → ℝ) : glue l f g v = g (right l v) :=
  ite_eq_right hv.not_ge

theorem glue_start (hp : 0 < l-δ) (f g : ℝ → ℝ) : glue l f g 0 = f 0 := by
  rw [glue_left hp.le,left,zero_div]

theorem glue_mid (hp : 0 < l-δ) (f g : ℝ → ℝ) : glue l f g (l-δ) = f 1 := by
  rw [glue_left le_rfl,left,div_self hp.ne']

theorem glue_end (l : ℝ) (f g : ℝ → ℝ) : glue l f g l = g 1 := by
  rw [glue_right (sub_lt_self _ δ_pos),right_end]

theorem glue_right' (hp : 0 < l-δ) (he : f 1 = g 0) (hv : l-δ ≤ v) :
    glue l f g v = g (right l v) := by
  rcases hv.eq_or_lt with rfl|hv
  · rw [glue_mid hp,right_start,he]
  exact glue_right hv _ _

theorem right_cont (l : ℝ) (hg : ContinuousOn g (Icc 0 1)) :
    ContinuousOn (g ∘ right l) (Icc (l-δ) l) :=
  hg.comp (by unfold right; fun_prop) (right_map l)

theorem glue_cont (hp : 0 < l-δ) (he : f 1 = g 0)
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    ContinuousOn (glue l f g) (Icc 0 l) := by
  have h₁ : ContinuousOn (glue l f g) (Icc 0 (l-δ)) :=
    (hf.comp (by unfold left; fun_prop) (left_map hp)).congr (fun _ hv => glue_left hv.2 _ _)
  have h₂ : ContinuousOn (glue l f g) (Icc (l-δ) l) :=
    (right_cont l hg).congr (fun _ hv => glue_right' hp he hv.1)
  apply (h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc).mono
  intro x hx
  exact (le_total x (l-δ)).imp (fun h => ⟨hx.1,h⟩) (fun h => ⟨h,hx.2⟩)

theorem right_mono (l : ℝ) (hg : StrictMonoOn g (Icc 0 1)) :
    StrictMonoOn (g ∘ right l) (Icc (l-δ) l) :=
  hg.comp (fun _ _ _ _ h => div_lt_div_of_pos_right (sub_lt_sub_right h _) δ_pos) (right_map l)

theorem glue_mono (hp : 0 < l-δ) (he : f 1 = g 0)
    (hf : StrictMonoOn f (Icc 0 1)) (hg : StrictMonoOn g (Icc 0 1)) :
    StrictMonoOn (glue l f g) (Icc 0 l) := by
  have h₁ : StrictMonoOn (glue l f g) (Icc 0 (l-δ)) := by
    intro x hx y hy hxy
    rw [glue_left hx.2,glue_left hy.2]
    exact hf (left_map hp hx) (left_map hp hy) (div_lt_div_of_pos_right hxy hp)
  have h₂ : StrictMonoOn (glue l f g) (Icc (l-δ) l) := by
    intro x hx y hy hxy
    rw [glue_right' hp he hx.1,glue_right' hp he hy.1]
    exact right_mono l hg hx hy hxy
  intro x hx y hy hxy
  rcases lt_or_ge x (l-δ) with h|h
  · rcases le_or_gt y (l-δ) with u|u
    · exact h₁ ⟨hx.1,h.le⟩ ⟨hy.1,u⟩ hxy
    exact (h₁ ⟨hx.1,h.le⟩ (right_mem_Icc.mpr hp.le) h).trans
      (h₂ (left_mem_Icc.mpr (sub_le_self _ δ_pos.le)) ⟨u.le,hy.2⟩ u)
  exact h₂ ⟨h,hx.2⟩ ⟨h.trans hxy.le,hy.2⟩ hxy

theorem glue_left_deriv (hp : 0 < l-δ) (hv : v ∈ Ioo 0 (l-δ))
    (hf : HasDerivWithinAt f d (Icc 0 1) (left l v)) (g : ℝ → ℝ) :
    HasDerivAt (glue l f g) (d/(l-δ)) v := by
  have hu := left_in hp hv
  have hd : HasDerivAt (left l) (1/(l-δ)) v := (hasDerivAt_id' v).div_const _
  have he := (hf.hasDerivAt (Icc_mem_nhds hu.1 hu.2)).comp v hd
  rw [← mul_div_assoc,mul_one] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hv.2] with z hz
  exact glue_left (le_of_lt hz) _ _

theorem right_deriv (hv : v ∈ Ioo (l-δ) l)
    (hg : HasDerivWithinAt g d (Icc 0 1) (right l v)) :
    HasDerivAt (g ∘ right l) (d/δ) v := by
  have hu := right_in hv
  have hd : HasDerivAt (right l) (1/δ) v := ((hasDerivAt_id' v).sub_const _).div_const _
  have he := (hg.hasDerivAt (Icc_mem_nhds hu.1 hu.2)).comp v hd
  rwa [← mul_div_assoc,mul_one] at he

theorem glue_right_deriv (hv : v ∈ Ioo (l-δ) l)
    (hg : HasDerivWithinAt g d (Icc 0 1) (right l v)) (f : ℝ → ℝ) :
    HasDerivAt (glue l f g) (d/δ) v := by
  apply (right_deriv hv hg).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hv.1] with z hz
  exact glue_right hz _ _

end Sharp.IID.Middle.Arcs
