module

public import ProphetSecretary.Proofs.FO.ArrivalQuantiles
import Mathlib.Tactic.Linarith

/-! The inverse transform in the definition of the Stieltjes law in free-order.tex,
lines 340–355. We work on the whole real line, including both endpoints. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.FO.Arrival

variable {n : ℕ} {X : Family n} {a : Fin n → ℝ}


def inverse (f : ℝ → ℝ) (u : ℝ) := sInf {x | 0 ≤ x ∧ u ≤ f x}

theorem inv_mem {f : ℝ → ℝ} {d : ℝ} (hc : Continuous f) (h0 : f 0 = 0)
    (hd : 0 ≤ d) (he : f d = 1) {u : ℝ} (hu : u ∈ Ioc 0 1) :
    inverse f u ∈ Icc 0 d ∧ f (inverse f u) = u := by
  let s := {x | 0 ≤ x ∧ u ≤ f x}
  have hs : IsClosed s := isClosed_Ici.inter (isClosed_le continuous_const hc)
  have hds : d ∈ s := ⟨hd, hu.2.trans_eq he.symm⟩
  have hb : BddBelow s := ⟨0, fun _ hx => hx.1⟩
  have hq : inverse f u ∈ s := hs.csInf_mem ⟨d,hds⟩ hb
  refine ⟨⟨hq.1, csInf_le hb hds⟩, le_antisymm ?_ hq.2⟩
  by_contra! h
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc hq.1 hc.continuousOn
    (show u ∈ Icc (f 0) (f (inverse f u)) from ⟨h0.le.trans hu.1.le, h.le⟩)
  have hle : inverse f u ≤ x := csInf_le hb ⟨hx.1, hx'.ge⟩
  rw [le_antisymm hle hx.2, hx'] at h
  exact h.false

theorem inv_aemeas {f : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d) (he : f d = 1) :
    AEMeasurable (inverse f) uniform := by
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc
  apply Monotone.measurable
  intro u v huv
  exact csInf_le_csInf ⟨0, fun _ hx => hx.1⟩ ⟨d,hd,v.2.2.trans_eq he.symm⟩
    (fun _ hx => ⟨hx.1, le_trans huv hx.2⟩)

theorem uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Ioc]

theorem uniform_mem : ∀ᵐ u ∂uniform, u ∈ Ioc (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

theorem uniform_cdf {x : ℝ} (hx : x ∈ Icc 0 1) : uniform.real (Iic x) = x := by
  rw [uniform, measureReal_restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic,
    inf_eq_right.mpr hx.2, Real.volume_real_Ioc, sub_zero, max_eq_left hx.1]

def dropF (X : Family n) (a : Fin n → ℝ) (i : Fin n) (r : ℝ) :=
  1 - πwin X i (a i * r)

theorem dropF_end (X : Family n) (ha : Speeds a) (i : Fin n) :
    dropF X a i (1 / a i) = 1 := by
  rw [dropF, mul_one_div_cancel (ha.1 i).ne']
  simp [πwin]

theorem dropF_cont (hX : Regular X) (a : Fin n → ℝ) (i : Fin n) : Continuous (dropF X a i) :=
  continuous_const.sub ((pi_cont hX i).comp (continuous_const.mul continuous_id))

theorem inv_drop (hX : Regular X) (ha : Speeds a) (i : Fin n)
    {u : ℝ} (hu : u ∈ Ioc 0 1) :
    inverse (dropF X a i) u ∈ Icc 0 (1 / a i) ∧
    dropF X a i (inverse (dropF X a i) u) = u :=
  inv_mem (dropF_cont hX a i) (by simp [dropF,πwin]) (div_nonneg zero_le_one (ha.1 i).le)
    (dropF_end X ha i) hu

theorem drop_meas (X : Family n) (ha : Speeds a) (i : Fin n) :
    AEMeasurable (inverse (dropF X a i)) uniform :=
  inv_aemeas (div_nonneg zero_le_one (ha.1 i).le) (dropF_end X ha i)

theorem drop_prob (_hX : Regular X) (ha : Speeds a) (i : Fin n) :
    IsProbabilityMeasure (dropLaw X a i) := by
  have := uniform_prob
  constructor
  change uniform.map (inverse (dropF X a i)) univ = 1
  rw [Measure.map_apply_of_aemeasurable (drop_meas X ha i) MeasurableSet.univ,
    preimage_univ, measure_univ]

theorem drop_noAtoms (hX : Regular X) (ha : Speeds a) (i : Fin n) :
    NullSingletonClass (dropLaw X a i) := by
  constructor
  intro r
  change uniform.map (inverse (dropF X a i)) {r} = 0
  rw [Measure.map_apply_of_aemeasurable (drop_meas X ha i) (measurableSet_singleton _)]
  apply measure_mono_null_ae _ (show uniform {dropF X a i r} = 0 by
    unfold uniform; exact measure_singleton _)
  filter_upwards [uniform_mem] with u hu
  intro hr
  change inverse (dropF X a i) u = r at hr
  exact ((inv_drop hX ha i hu).2.symm.trans (congrArg (dropF X a i) hr))

theorem drop_support (hX : Regular X) (ha : Speeds a) (i : Fin n) :
    ∀ᵐ r ∂dropLaw X a i, r ∈ Icc 0 (1 / a i) := by
  apply (ae_map_iff (drop_meas X ha i) measurableSet_Icc).mpr
  filter_upwards [uniform_mem] with u hu using (inv_drop hX ha i hu).1

theorem drop_cdf (hX : Regular X) (ha : Speeds a) (i : Fin n) (r : ℝ) :
    (dropLaw X a i).real (Iic r) = 1 - πwin X i (a i*r) := by
  change (uniform.map (inverse (dropF X a i))).real (Iic r) = dropF X a i r
  have hmem : dropF X a i r ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr (pi_mem hX i _).2, sub_le_self _ (pi_mem hX i _).1⟩
  rw [← uniform_cdf hmem, Measure.real, Measure.map_apply_of_aemeasurable (drop_meas X ha i)
    measurableSet_Iic]
  apply measureReal_congr
  filter_upwards [uniform_mem] with u hu
  change (inverse (dropF X a i) u ≤ r) ↔ (u ≤ dropF X a i r)
  constructor
  · intro h
    exact (inv_drop hX ha i hu).2.ge.trans
      (sub_le_sub_left (pi_anti hX i (mul_le_mul_of_nonneg_left h (ha.1 i).le)) _)
  · intro h
    have hr : 0 ≤ r := by
      by_contra! hr
      have hz : dropF X a i r = 0 := by
        simp [dropF, πwin, mul_nonpos_of_nonneg_of_nonpos (ha.1 i).le hr.le]
      exact hu.1.not_ge (h.trans_eq hz)
    exact csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hr, h⟩

theorem drop_tail (hX : Regular X) (ha : Speeds a) (i : Fin n) (r : ℝ) :
    (dropLaw X a i).real (Ioi r) = πwin X i (a i*r) := by
  have := drop_prob hX ha i
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    drop_cdf hX ha, sub_sub_cancel]

end Sharp.FO.Arrival
