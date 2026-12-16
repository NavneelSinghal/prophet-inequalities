module

public import ProphetSecretary.Proofs.Games.SlotsCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Slots
open Game

variable {F : Game} {ν : Law} {s K : ℝ}

def error (K γ : ℝ) (m : ℕ) :=
  K * (Real.pi*γ/(2*sqrt m)+γ^2/(2*m))

theorem error_tendsto (K γ : ℝ) : Tendsto (error K γ) atTop (𝓝 0) := by
  have ha : Tendsto (fun m : ℕ => Real.pi*γ/(2*sqrt m)) atTop (𝓝 0) := by
    simp_rw [div_mul_eq_div_div]
    exact (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  have hb : Tendsto (fun m : ℕ => γ^2/(2*m)) atTop (𝓝 0) := by
    simp_rw [div_mul_eq_div_div]
    exact tendsto_natCast_atTop_atTop.const_div_atTop _
  unfold error
  simpa using (ha.add hb).const_mul K

/-- Two comparisons used at the end of the proof of Lemma lem:slots in ps/limits.tex. The first
concerns observable failures. The second concerns rates of streams alone. -/
def online_bound (F : Game) (ν : Law) (K : ℝ) :=
  ∀ (m N : ℕ), 1 ≤ m → N ≤ m →
    |(F.addStream (ENNReal.ofReal ((N:ℝ)/m) • ν)).V - (F.slots m N ν).V|
      ≤ error K (ν.real univ) m

def stream_bound (F : Game) (ν : Law) (s K : ℝ) :=
  ∀ r ∈ Icc (0:ℝ) 1,
    |(F.addStream (ENNReal.ofReal r • ν)).V - (F.addStream (ENNReal.ofReal s • ν)).V|
      ≤ K * ν.real univ * |r-s|

theorem slotError_le (hs : s ∈ Icc 0 1) (hK : 0 ≤ K) (ho : online_bound F ν K)
    (hr : stream_bound F ν s K) (m : ℕ) (hm : 1 ≤ m) :
    F.slotError ν s m ≤ error K (ν.real univ) m + (K+1)*ν.real univ / √m := by
  let γ := ν.real univ
  have hγ : 0 ≤ γ := measureReal_nonneg
  have hi := (integrable_const (μ:=clocksLaw m) (error K γ m)).add
    ((clockCount_fraction_integrable m s).const_mul ((K+1)*γ))
  unfold slotError
  refine (integral_mono_of_nonneg (.of_forall fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    hi (.of_forall fun t => ?_)).trans ?_
  · let N := clockCount m s t
    have hN := clockCount_le s t
    have hm' : 0 < (m:ℝ) := by positivity
    have hq : (N:ℝ) / m ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one hm').mpr (by exact_mod_cast hN)⟩
    have he := (abs_sub_le (F.slots m N ν).V
      (F.addStream (ENNReal.ofReal ((N:ℝ)/m) • ν)).V (F.addStream (ENNReal.ofReal s • ν)).V).trans
      (add_le_add ((abs_sub_comm _ _).trans_le (ho m N hm hN)) (hr _ hq))
    exact (add_le_add he (no_success_le hγ hs.1 N m)).trans_eq (by
      simp only [Pi.add_apply, N, γ]
      ring)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) ((clockCount_fraction_integrable m s).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (clockCount_fraction m hm hs)
      (mul_nonneg (add_nonneg hK zero_le_one) hγ)).trans_eq (by rw [mul_one_div]))

/-- Mean convergence over the unconditional pending set in ps/limits.tex.
No conditioning on a stopping event is used. -/
theorem slotError_tendsto (hs : s ∈ Icc 0 1) (hK : 0 ≤ K) (ho : online_bound F ν K)
    (hr : stream_bound F ν s K) : Tendsto (F.slotError ν s) atTop (𝓝 0) := by
  have ht := (error_tendsto K (ν.real univ)).add
    ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop ((K+1)*ν.real univ))
  rw [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact .of_forall fun _ => integral_nonneg fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  · exact (eventually_ge_atTop 1).mono fun m hm => slotError_le hs hK ho hr m hm

end Sharp.PS.Slots
