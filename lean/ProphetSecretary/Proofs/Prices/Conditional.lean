module

public import ProphetSecretary.Proofs.Prices.ConditionalFirst
public import ProphetSecretary.Proofs.Prices.ConditionalStretch
public import ProphetSecretary.Proofs.Prices.ConditionalLimit
public import ProphetSecretary.Proofs.Games.PercentileWaitLaw

/-! Conditional ratio, ran.tex:849–957. Substitute u = s/ξ and integrate
over the independent pending labels at relative time u. For infinitely
many labels, use the prefix limit and the one-sided estimate for
strict eligibility. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Prices
namespace Conditional
open PS PS.Flow

variable {E : Normal} {ξ : ℝ} {S : State}

theorem change_clock (h : E.valid) (hS : (S : Set ℕ) ⊆ E.ordinary.active)
    (hξ : ξ ∈ Ioc 0 1) (f : ℝ → ℝ) (g : State → ℝ → ℝ)
    (hg : ∀ A ⊆ S, ∀ u ∈ Ioc (0:ℝ) 1,
      f (E.ordinary.v A (ξ*u)) / fail E.ordinary A (ξ*u) = g A u) :
    conditional E.ordinary S ξ f = ξ * ∫ u in (0:ℝ)..1, average S g u := by
  let F := E.ordinary.subset S ξ
  let k (s : ℝ) (A : Set ℕ) := f (E.ordinary.v A s) / fail E.ordinary A s
  let j (s : ℝ) := ∫ w, k s (F.pending w (1-s/ξ)) ∂F.sample
  have he : (∫ u in (0:ℝ)..1, j (ξ*u)) = ∫ u in (0:ℝ)..1, average S g u := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun u hu => ?_)
    rw [uIoc_of_le zero_le_one] at hu
    have ha : F.active = (S : Set ℕ) := inter_eq_right.mpr hS
    have hb : F.bounded E.G.V := Game.bounded_subset (Area.obound h) S (Ioc_subset_Icc_self hξ)
    unfold j Game.pending
    rw [ha,mul_div_cancel_left₀ _ hξ.1.ne',Percentile.pending_average hb S hu (k (ξ*u))]
    exact Finset.sum_congr rfl fun A hA => congrArg (_ * ·)
      (hg A (Finset.mem_powerset.mp hA) u hu)
  rw [← he,intervalIntegral.integral_comp_mul_left j hξ.1.ne',mul_zero,mul_one,
    smul_eq_mul,mul_inv_cancel_left₀ hξ.1.ne']
  rfl

theorem finite_ratio (h : E.valid) (hb : E.d < top E)
    (hS : (S : Set ℕ) ⊆ E.ordinary.active) (hξ : ξ ∈ Ioc 0 1) :
    (data E).Z * conditional E.ordinary S ξ (fun x => ind (x < E.a)) ≤
      conditional E.ordinary S ξ (fun x => pos (E.a-x)) := by
  let P := gamePlan E ξ ξ
  have hh (A : State) (hA : A ⊆ S) (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :=
    first h ((Finset.coe_subset.mpr hA).trans hS) hξ hu
  rw [change_clock h hS hξ _ P.accept (fun A hA u hu => (hh A hA u hu).1),
    change_clock h hS hξ _ P.surplus (fun A hA u hu => (hh A hA u hu).2),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (relative_ratio h hb hS hξ) hξ.1.le

end Conditional

theorem conditional_ratio_verified (E : Normal) (h : E.valid) (hb : E.d < top E)
    (S : Set ℕ) (hS : S ⊆ E.ordinary.active) (ξ : ℝ) (hξ : ξ ∈ Ioc 0 1) :
    (data E).Z * conditional E.ordinary S ξ (fun x => ind (x < E.a)) ≤
      conditional E.ordinary S ξ (fun x => pos (E.a-x)) :=
  Conditional.of_finite h hS hξ (Conditional.Z_nonneg h) fun _ hT =>
    Conditional.finite_ratio h hb hT hξ

end Sharp.Prices
