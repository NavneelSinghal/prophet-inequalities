module

public import ProphetSecretary.Proofs.Finite.ClockValue
public import ProphetSecretary.Proofs.Finite.Half
public import ProphetSecretary.Proofs.Games.SlotsRate
import Mathlib.Tactic.Linarith

/-! The finite games in ps/limits.tex (restricted comparison) and
ps/conclusion.tex (finite approximations) have the same slots. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical ENNReal Sharp.Cloud Topology

namespace Sharp.PS.Restricted

variable {B d J : ℝ} {ν : Law} {m : ℕ}

theorem bounded (hd : d ∈ Icc 0 B) (hν : ν univ < ⊤)
    (hb : ∀ᵐ y ∂ν, y ∈ Icc 0 B) (hJ : 0 ≤ J) : (restricted d ν J).bounded B := by
  refine ⟨hd.1.trans hd.2,hJ, fun _ _ => ⟨IID.Finite.dirac_offer hd.1,?_⟩,
    hb,(measure_mono (subset_univ _)).trans_lt hν,fun x _ => ?_⟩
  · simpa [restricted] using hd.2
  · rw [Game.intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi]
    refine ENNReal.add_lt_top.mpr ⟨(measure_mono (subset_univ _)).trans_lt hν,?_⟩
    rw [tsum_eq_single 0]
    · rw [ite_eq_left (show 0 ∈ (restricted d ν J).active from rfl)]
      exact measure_lt_top ((Measure.dirac d).restrict (Ioi 0)) _
    · intro i hi
      simp [restricted,hi]

theorem background (hd : d ∈ Icc 0 B) : (restricted d 0 0).bounded B :=
  bounded hd (by simp) (by simp) le_rfl

/-- Slot indices precede the constant label in Game.slots, whereas anchored
puts the constant at index zero. -/
def labels (m : ℕ) : Fin (m+1) ↪ ℕ where
  toFun := Fin.cases m (fun j => j.val)
  inj' := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp <;> omega

def draws (d : ℝ) (ν : Law) (m : ℕ) :=
  anchored m d (maxLaw ((m : ℝ≥0∞)⁻¹ • ν))

theorem realizes (d : ℝ) (ν : Law) (m : ℕ) :
    Clocks.Realizes ((restricted d 0 0).slots m m ν) (draws d ν m) (labels m) := by
  constructor
  · ext i
    constructor
    · rintro (hi|⟨j,hj,rfl⟩)
      · exact ⟨(⟨i,hi⟩ : Fin m).succ,by simp [labels]⟩
      · have : j = 0 := hj
        exact ⟨0,by simp [this,labels]⟩
    · rintro ⟨j,rfl⟩
      cases j using Fin.cases with
      | zero => exact Or.inr ⟨0,rfl,by simp [labels]⟩
      | succ j => exact Or.inl (by simp [labels])
  · intro j
    cases j using Fin.cases with
    | zero => simp [Game.slots,labels,restricted,draws,anchored]
    | succ i => simp [Game.slots,labels,draws,anchored,i.isLt]
  · rfl

theorem offers (hd : d ∈ Icc 0 B) (hν : positiveMarks ν B) (hm : 1 ≤ m) :
    ∀ i, Offer (draws d ν m i) :=
  IID.Finite.anchored_offers hd.1
    (Slots.maxLaw_offer (hν.smul (ENNReal.inv_lt_top.mpr (by positivity))) (hd.1.trans hd.2)).1

theorem slots_value (hd : d ∈ Icc 0 B) (hν : positiveMarks ν B) (hm : 1 ≤ m) :
    ((restricted d 0 0).slots m m ν).V = secretary (draws d ν m) :=
  Clocks.value_eq (Game.bounded_slots (background hd) hν hm m) (realizes d ν m)
    rfl rfl (offers hd hν hm)

theorem stream_eq (d : ℝ) (ν : Law) (hm : 1 ≤ m) :
    (restricted d 0 0).addStream (ENNReal.ofReal ((m:ℝ)/m) • ν) = restricted d ν 0 := by
  have hp : (m:ℝ) ≠ 0 := by positivity
  simp [Game.addStream,restricted,div_self hp]

theorem prophet_eq (hd : d ∈ Icc 0 B) (hν : positiveMarks ν B) (hm : 1 ≤ m) :
    prophet (draws d ν m) = (restricted d ν 0).P := by
  let L := (restricted d 0 0).slots m m ν
  let R := restricted d ν 0
  have hp : L.P = 0 + prophet (draws d ν m) :=
    Clocks.prophet_eq (Game.bounded_slots (background hd) hν hm m) (realizes d ν m)
      (offers hd hν hm)
  have he : R.sample.map R.M = L.sample.map L.M := by
    have hc := Slots.maximum_eq (background hd) hν m m hm
    simpa only [stream_eq d ν hm] using hc
  rw [zero_add] at hp
  rw [← hp,Game.P,Game.P]
  have hi (G : Game) : (∫ x, x ∂G.sample.map G.M) = ∫ ω, G.M ω ∂G.sample :=
    integral_map G.measurable_M.aemeasurable measurable_id.aestronglyMeasurable
  rw [← hi,← hi,← he]
  rfl


theorem slot_bound (hd : d ∈ Icc 0 B) (hν : positiveMarks ν B) (hm : 1 ≤ m)
    (hs : Slots.online_bound (restricted d 0 0) ν B) :
    |(restricted d ν 0).V - secretary (draws d ν m)| ≤ Slots.error B (ν.real univ) m := by
  have he := hs m m hm le_rfl
  rwa [stream_eq d ν hm,slots_value hd hν hm] at he

theorem finite_comparison (hd : 0 ≤ d) {μ : Law} (hμ : Offer μ) (hm : 1 ≤ m) :
    C * prophet (anchored m d μ) ≤ secretary (anchored m d μ) := by
  have hc : C ≤ cn m := by
    refine csInf_le ⟨0, ?_⟩ ⟨m,hm,rfl⟩
    rintro _ ⟨i,_,rfl⟩
    exact IID.Finite.cn_nonneg i
  have hp := IID.Finite.P_ge hμ d m
  rw [IID.Finite.secretary_eq m hd hμ]
  by_cases hx : 0 < prophet (anchored m d μ)
  · exact (mul_le_mul_of_nonneg_right hc hx.le).trans (IID.Finite.cn_le m hd hμ hx)
  · rw [IID.Finite.prophet_eq _ hd hμ] at hx ⊢
    rw [le_antisymm (not_lt.mp hx) (hd.trans hp),mul_zero]
    exact IID.Finite.U_nonneg m hd μ

/-- First take zero running reward in the restricted comparison. -/
theorem stream_comparison (hd : d ∈ Icc 0 B) (hν : positiveMarks ν B)
    (hs : Slots.online_bound (restricted d 0 0) ν B) :
    C * (restricted d ν 0).P ≤ (restricted d ν 0).V := by
  have he := (Slots.error_tendsto B (ν.real univ)).const_add (restricted d ν 0).V
  rw [add_zero] at he
  apply ge_of_tendsto he
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hμ := (Slots.maxLaw_offer (hν.smul
    (ENNReal.inv_lt_top.mpr (show 0 < (m : ℝ≥0∞) by positivity))) (hd.1.trans hd.2)).1
  have hc : C * prophet (draws d ν m) ≤ secretary (draws d ν m) := finite_comparison hd.1 hμ hm
  rw [prophet_eq hd hν hm] at hc
  exact hc.trans (by linarith [(abs_le.mp (slot_bound hd hν hm hs)).1])


end Sharp.PS.Restricted
