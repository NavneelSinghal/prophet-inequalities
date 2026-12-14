module

public import ProphetSecretary.Proofs.Prices.ConditionalScalar
public import ProphetSecretary.Proofs.Prices.ConditionalClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Stretching time, ran.tex:857–881. At relative time u the stream has
mass proportional to ξu. Stretching the clock changes just the running
reward, from ξu to ρu. Thus the generating function does not change. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Prices.Conditional
open PS PS.Flow

def gamePlan (E : Normal) (ξ ρ : ℝ) : Plan :=
  let H := shifted E
  ⟨E.a, ξ*H.γ, ρ + ξ*(∫ y, y-E.a ∂H.G.ν), H.odds, fun j => H.odds j * (H.mean j-E.a)⟩

variable {E : Normal} {ξ ρ u : ℝ} {S : State}

theorem scale_mem (hξ : ξ ∈ Ioc 0 1) (hu : u ∈ Ioc 0 1) : ξ*u ∈ Ioc (0:ℝ) 1 :=
  ⟨mul_pos hξ.1 hu.1,(mul_le_of_le_one_right hξ.1.le hu.2).trans hξ.2⟩

theorem excess_nonneg (h : E.valid) :
    0 ≤ ∫ y, y-E.a ∂(shifted E).G.ν :=
  integral_nonneg_of_ae ((marks h).mono fun _ hy => sub_nonneg.mpr hy)

theorem gamePlan_good (h : E.valid) (hS : (S : Set ℕ) ⊆ E.ordinary.active)
    (hξ : ξ ∈ Ioc 0 1) (hρ : 0 ≤ ρ) : (gamePlan E ξ ρ).Good S := by
  refine ⟨a_pos h,mul_nonneg hξ.1.le measureReal_nonneg,
    add_nonneg hρ (mul_nonneg hξ.1.le (excess_nonneg h)),?_,?_⟩
  · exact fun i hi => First.odds_nonneg (labels h i (hS hi)).1
  · exact fun i hi => (First.coeff_bounds (E := shifted E) (Area.obound h)
      (hS hi) (a_pos h).le (labels h i (hS hi))).1

theorem gen_eq (E : Normal) (ξ ρ : ℝ) (S : State) (u z : ℝ) :
    (gamePlan E ξ ρ).gen S u z = (shifted E).generating S (ξ*u) z := by
  unfold Plan.gen Normal.generating
  congr 1
  · simp only [gamePlan]
    congr 1
    ring
  exact (S.tprod_subtype (fun j => 1+(shifted E).odds j*z)).symm

theorem B_eq (E : Normal) (ξ ρ : ℝ) (S : State) (u : ℝ) :
    (gamePlan E ξ ρ).B S u = (shifted E).B S (ξ*u) +
      (ρ-ξ)*u * (∫ z in (0:ℝ)..1, (shifted E).generating S (ξ*u) z) := by
  let P := gamePlan E ξ ρ
  have hc (T : State) : Continuous (P.gen T u) :=
    (P.gen_cont T).comp (continuous_const.prodMk continuous_id)
  have hi (j : ℕ) (_ : j ∈ S) : IntervalIntegrable
      (fun z => P.c j * P.gen (S.erase j) u z) volume 0 1 :=
    ((hc _).intervalIntegrable _ _).const_mul _
  have hsum : (∑' j : ↥(S : Set ℕ), P.c j *
      (∫ z in (0:ℝ)..1, (shifted E).generating ((S : Set ℕ) \ {j.val}) (ξ*u) z)) =
      ∑ j ∈ S, P.c j * (∫ z in (0:ℝ)..1, (shifted E).generating (S.erase j) (ξ*u) z) := by
    refine (S.tsum_subtype (fun j => P.c j *
      (∫ z in (0:ℝ)..1, (shifted E).generating ((S : Set ℕ) \ {j}) (ξ*u) z))).trans ?_
    simp only [Finset.coe_erase]
  change P.B S u = ((1+∫ y, y-E.a ∂(shifted E).G.ν) * (ξ*u) * _) +
    (∑' j : ↥(S : Set ℕ), P.c j *
      (∫ z in (0:ℝ)..1, (shifted E).generating ((S : Set ℕ) \ {j.val}) (ξ*u) z)) + _
  rw [hsum,Plan.B]
  unfold Plan.b
  have his : IntervalIntegrable (fun z => ∑ j ∈ S, P.c j * P.gen (S.erase j) u z)
      volume 0 1 := by
    convert IntervalIntegrable.sum _ hi using 1
    ext
    simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_add (((hc S).intervalIntegrable _ _).const_mul _)
    his,intervalIntegral.integral_finsetSum hi,
    intervalIntegral.integral_const_mul]
  simp_rw [intervalIntegral.integral_const_mul]
  simp only [P,gen_eq]
  simp only [gamePlan]
  ring

theorem original_B (E : Normal) (ξ : ℝ) (S : State) (u : ℝ) :
    (gamePlan E ξ ξ).B S u = (shifted E).B S (ξ*u) := by
  simp [B_eq]

end Sharp.Prices.Conditional
