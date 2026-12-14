module

public import ProphetSecretary.Proofs.Windows.VariationCost

/-! The inverse in win:variation and transfer of null sets in both directions. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Variation
open Percentile

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

lemma transfer {F L : Fn} {P : ℝ → Prop} (hp : ∀ᵐ y : ℝ, y ∈ Ioo 0 b → P y)
    (hm : MapsTo F (Ioo 0 a) (Ioo 0 b)) (hl : LeftInvOn L F (Ioo 0 a))
    (hd : DifferentiableOn ℝ L (Ioo 0 b)) :
    ∀ᵐ x ∂volume.restrict (Icc 0 a), P (F x) := by
  let S := {y | ¬ (y ∈ Ioo 0 b → P y)}
  have sub : S ⊆ Ioo 0 b := fun y hy => by
    by_contra h
    exact hy (fun he => False.elim (h he))
  have hz := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (hd.mono sub) (ae_iff.mp hp)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo, ae_iff]
  apply measure_mono_null _ hz
  intro x hx
  by_cases h : x ∈ Ioo 0 a
  · exact ⟨F x, fun he => hx (fun _ => he (hm h)), hl h⟩
  exact False.elim (hx fun hx => False.elim (h hx))

namespace State

variable (s : State ρ G t c u) (d : Data ρ G M)
include s d

lemma strict : StrictMonoOn u.Y (Icc 0 t) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) s.cont
  rw [interior_Icc]
  intro x hx
  rw [(s.Y_deriv d hx).deriv]
  exact s.pos (Ioo_subset_Icc_self hx)

lemma left_inv : LeftInvOn (u.inverse t) u.Y (Icc 0 t) := by
  intro x hx
  apply IsLeast.csInf_eq
  exact ⟨⟨hx,le_rfl⟩, fun z hz => ((s.strict d).le_iff_le hx hz.1).mp hz.2⟩

lemma inv_spec (hy : y ∈ Icc 0 (u.Y t)) :
    u.inverse t y ∈ Icc 0 t ∧ u.Y (u.inverse t y) = y := by
  obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc s.slope.time.1 s.cont
    (show y ∈ Icc (u.Y 0) (u.Y t) by rwa [s.zero])
  rw [s.left_inv d hx]
  exact ⟨hx,rfl⟩

lemma inv_mono : MonotoneOn (u.inverse t) (Icc 0 (u.Y t)) := by
  intro x hx y hy hxy
  obtain ⟨hx',ex⟩ := s.inv_spec d hx
  obtain ⟨hy',ey⟩ := s.inv_spec d hy
  exact ((s.strict d).le_iff_le hx' hy').mp (by rwa [ex,ey])

lemma inv_cont : ContinuousOn (u.inverse t) (Icc 0 (u.Y t)) := by
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr s.slope.time.1) (s.w_cont d)
  have hp := s.pos hz
  apply (LipschitzOnWith.of_le_add_mul ⟨(u.w z)⁻¹,(inv_pos.mpr hp).le⟩ _).continuousOn
  intro x hx y hy
  change u.inverse t x ≤ u.inverse t y + (u.w z)⁻¹ * dist x y
  rw [← sub_le_iff_le_add', Real.dist_eq, inv_mul_eq_div, le_div_iff₀ hp]
  obtain ⟨hx',ex⟩ := s.inv_spec d hx
  obtain ⟨hy',ey⟩ := s.inv_spec d hy
  rcases le_total (u.inverse t x) (u.inverse t y) with l | l
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) hp.le).trans (abs_nonneg _)
  have h := intervalIntegral.integral_mono_on l (intervalIntegrable_const (c := u.w z))
    (subint s.slope.int hy'.1 l hx'.2) (fun r hr =>
      hmin (show r ∈ Icc 0 t from ⟨hy'.1.trans hr.1, hr.2.trans hx'.2⟩))
  rw [intervalIntegral.integral_const, smul_eq_mul, ← intervalIntegral.integral_interval_sub_left
    (subint s.slope.int le_rfl hx'.1 hx'.2) (subint s.slope.int le_rfl hy'.1 hy'.2)] at h
  refine h.trans ((le_abs_self _).trans_eq ?_)
  exact congrArg abs (congrArg₂ (· - ·) ((s.primitive hx').symm.trans ex)
    ((s.primitive hy').symm.trans ey))

lemma interior_map : MapsTo u.Y (Ioo 0 t) (Ioo 0 (u.Y t)) := by
  intro x hx
  have hx' := Ioo_subset_Icc_self hx
  exact ⟨s.zero.ge.trans_lt (s.strict d (left_mem_Icc.mpr s.slope.time.1) hx' hx.1),
    s.strict d hx' (right_mem_Icc.mpr s.slope.time.1) hx.2⟩

lemma inv_interior : MapsTo (u.inverse t) (Ioo 0 (u.Y t)) (Ioo 0 t) := by
  intro y hy
  obtain ⟨h,e⟩ := s.inv_spec d (Ioo_subset_Icc_self hy)
  exact ⟨((s.strict d).lt_iff_lt (left_mem_Icc.mpr s.slope.time.1) h).mp
    (by rw [s.zero,e]; exact hy.1), ((s.strict d).lt_iff_lt h (right_mem_Icc.mpr s.slope.time.1)).mp
    (by rw [e]; exact hy.2)⟩

lemma inv_deriv (hy : y ∈ Ioo 0 (u.Y t)) :
    HasDerivAt (u.inverse t) (u.w (u.inverse t y))⁻¹ y := by
  have hx := s.inv_interior d hy
  apply HasDerivAt.of_local_left_inverse
    ((s.inv_cont d).continuousAt (Icc_mem_nhds hy.1 hy.2))
    (s.Y_deriv d hx) (s.pos (Ioo_subset_Icc_self hx)).ne'
  filter_upwards [Icc_mem_nhds hy.1 hy.2] with z hz
  exact (s.inv_spec d hz).2

lemma pull {P : ℝ → Prop} (hp : ∀ᵐ y : ℝ, y ∈ unit → P y) :
    ∀ᵐ x ∂volume.restrict (Icc 0 t), P (u.Y x) := by
  refine transfer (L := u.inverse t) ?_ (s.interior_map d)
    (fun _ hx => s.left_inv d (Ioo_subset_Icc_self hx)) ?_
  · filter_upwards [hp] with y hy hy'
    exact hy ⟨hy'.1.le, hy'.2.le.trans (s.maps (right_mem_Icc.mpr s.slope.time.1)).2⟩
  · exact fun _ hy => (s.inv_deriv d hy).differentiableAt.differentiableWithinAt

lemma push {P : ℝ → Prop} (hp : ∀ᵐ x : ℝ, x ∈ Ioo 0 t → P x) :
    ∀ᵐ y ∂volume.restrict (Icc 0 (u.Y t)), P (u.inverse t y) :=
  transfer hp (s.inv_interior d) (fun _ hy => (s.inv_spec d (Ioo_subset_Icc_self hy)).2)
    (fun _ hx => (s.Y_deriv d hx).differentiableAt.differentiableWithinAt)

end State

end Sharp.Windows.Variation
