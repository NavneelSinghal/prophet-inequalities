module

public import ProphetSecretary.Proofs.Games.SlotsEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Slots
open Game

variable {F : Game} {ν : Law} {B K : ℝ}

/-- The probability that some slot contains at least two points. -/
def collision (N : ℕ) (θ : ℝ) :=
  (Measure.pi (fun _ : Fin N => poissonMeasure θ.toNNReal)).real
    {t | ∃ i, 2 ≤ t i}

def additional (N : ℕ) (θ : ℝ) :=
  ∫ u in (0:ℝ)..1, extraMean N (1 - exp (-θ)) θ u

theorem additional_nonneg (N : ℕ) (θ : ℝ) : 0 ≤ additional N θ := by
  rw [additional,intervalIntegral.integral_of_le zero_le_one]
  exact integral_nonneg fun _ => integral_nonneg fun _ => le_max_right _ _

theorem discrepancy_le {m N : ℕ} (hm : 1 ≤ m) (hN : N ≤ m) {γ : ℝ} (hγ : 0 ≤ γ) :
    additional N (γ/m) + collision N (γ/m) ≤ π*γ/(2*√m) + γ^2/(2*m) := by
  have hh := any_collision N (γ/m).toNNReal
  rw [Real.coe_toNNReal _ (by positivity)] at hh
  exact (add_le_add le_rfl hh).trans (total_error_le hm hN hγ)

/-- Transferring a policy in the first game to the second need only bound
its expected reward by the second game's supremum plus the loss. -/
def compare (H L : Game) (K p : ℝ) :=
  ∀ r : Policy, H.Legal r → H.value r ≤ L.V + K * p

theorem V_le_of_compare {H L : Game} {p : ℝ} (h : compare H L K p) :
    H.V ≤ L.V + K*p := by
  refine csSup_le ⟨_,wait,H.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  exact h r hr

theorem slots_zero (F : Game) (ν : Law) (m : ℕ) : F.slots m 0 ν = F := by
  simp [slots]

theorem V_diff_le {H L : Game} (hH : H.bounded B) (hL : L.bounded B)
    (hj : H.J = L.J) (hb : H.bonus = 0) (hb' : L.bonus = 0) :
    |H.V-L.V| ≤ B := by
  have hs := V_upper hH
  have hs' := wait_le_V hH
  have hl := V_upper hL
  have hl' := wait_le_V hL
  rw [abs_sub_le_iff]
  rw [hb,abs_zero] at hs
  rw [hb',abs_zero] at hl
  constructor <;> linarith

/-- Only the nontrivial range needs policy simulations. In the first
direction the loss is restricted to collisions, and in the reverse direction
there can also be simulated successes absent from the real stream. -/
theorem online_of_comparisons (hF : F.bounded B) (hb : F.bonus = 0) (hν : positiveMarks ν B)
    (hK : 0 ≤ K)
    (hsim : ∀ (m N : ℕ), 1 ≤ m → 0 < N → N ≤ m → error K (ν.real univ) m < B →
      let S := F.addStream (ENNReal.ofReal ((N:ℝ)/m) • ν)
      let L := F.slots m N ν
      let θ := ν.real univ/m
      compare S L K (collision N θ) ∧ compare L S K (additional N θ + collision N θ)) :
    online_bound F ν K := by
  intro m N hm hN
  let S := F.addStream (ENNReal.ofReal ((N:ℝ)/m) • ν)
  let L := F.slots m N ν
  let θ := ν.real univ/m
  have hS : S.bounded B := bounded_addStream hF (hν.smul ENNReal.ofReal_lt_top)
  have hL : L.bounded B := bounded_slots hF hν hm N
  by_cases he : B ≤ error K (ν.real univ) m
  · exact (V_diff_le hS hL rfl hb hb).trans he
  by_cases h0 : N = 0
  · subst N
    simp only [slots_zero, Nat.cast_zero,zero_div,ENNReal.ofReal_zero,zero_smul,addStream,add_zero,
      sub_self,abs_zero]
    unfold error
    have := measureReal_nonneg (μ:=ν) (s:=univ)
    positivity
  obtain ⟨hsl,hls⟩ := hsim m N hm (Nat.pos_of_ne_zero h0) hN (lt_of_not_ge he)
  have hd : K * (additional N θ + collision N θ) ≤ error K (ν.real univ) m :=
    mul_le_mul_of_nonneg_left (discrepancy_le hm hN measureReal_nonneg) hK
  have hd' := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (additional_nonneg N θ) : collision N θ ≤ _) hK).trans hd
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_iff_le_add'.mpr (V_le_of_compare hsl)).trans hd',
    (sub_le_iff_le_add'.mpr (V_le_of_compare hls)).trans hd⟩

/-- A coupling is used only to compare rewards. The simulated policy q
must already be legal on the other game's own observations. -/
theorem policy_coupling {H L : Game} (hH : H.bounded B) (hL : L.bounded B)
    (hb : H.bonus = 0) (hb' : L.bonus = 0) (hK : B + H.J ≤ K)
    {r q : Policy} (hr : H.Legal r) (hq : L.Legal q)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g : Ω → ℝ × Sample} (hf : MeasurePreserving f μ (uniform.prod H.sample))
    (hg : MeasurePreserving g μ (uniform.prod L.sample))
    {D : Set Ω} (hD : MeasurableSet D) {p : ℝ} (hp : μ.real D ≤ p)
    (he : ∀ᵐ ω ∂μ, ω ∉ D → H.score (H.play r (f ω)) ≤ L.score (L.play q (g ω))) :
    H.value r ≤ L.V + K*p := by
  have hk := (add_nonneg hH.1 hH.2.1).trans hK
  have h₁ := hf.integrable_comp_of_integrable (integrable_score hH hr)
  have h₂ := hg.integrable_comp_of_integrable (integrable_score hL hq)
  have h₃ := (integrable_const (μ:=μ) K).indicator hD
  have hle : (∫ ω, H.score (H.play r (f ω)) ∂μ) ≤
      ∫ ω, L.score (L.play q (g ω)) + D.indicator (fun _ => K) ω ∂μ := by
    refine integral_mono_ae h₁ (h₂.add h₃) ?_
    filter_upwards [he,hf.quasiMeasurePreserving.ae (score_bounds_ae hH r),
      hg.quasiMeasurePreserving.ae (score_nonneg_ae hL hb' q)] with ω he' hh hl
    change H.score (H.play r (f ω)) ≤ L.score (L.play q (g ω)) + D.indicator (fun _ => K) ω
    by_cases hd : ω ∈ D
    · rw [indicator_of_mem hd]
      rw [hb,abs_zero,add_zero] at hh
      exact ((le_abs_self _).trans (hh.trans hK)).trans (le_add_of_nonneg_left hl)
    · rw [indicator_of_notMem hd,add_zero]
      exact he' hd
  have hm (G : Game) (q : Policy) (hq : G.Legal q) (f : Ω → ℝ × Sample)
      (hf : MeasurePreserving f μ (uniform.prod G.sample)) :
      (∫ ω, G.score (G.play q (f ω)) ∂μ) = G.value q := by
    rw [value, ← hf.map_eq]
    exact (integral_map hf.measurable.aemeasurable
      (G.measurable_score.comp hq.1).aestronglyMeasurable).symm
  have hi : Integrable (fun ω => L.score (L.play q (g ω))) μ := h₂
  rw [integral_add hi h₃,hm H r hr f hf,hm L q hq g hg,integral_indicator hD,setIntegral_const,
    smul_eq_mul,mul_comm (μ.real D)] at hle
  exact hle.trans (add_le_add (value_le_V hL hq) (mul_le_mul_of_nonneg_left hp hk))

end Sharp.PS.Slots
