module

public import ProphetSecretary.Proofs.FO.ArrivalSurvival
import Mathlib.Tactic.Linarith

/-! Free-order.tex lines 1003–1014. The rival survival product decreases with
the target g. Its product with the density is exactly g. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Big
open Arrival

variable {n : ℕ} {X : Family n} {a : Fin n → ℝ} {g g' : ℝ}

theorem kernelP_mono (hg : g ∈ Ioo 0 1) (hg' : g' ∈ Ioo 0 1) (h : g ≤ g')
    {t : ℝ} (ht : t ≤ 1) : kernelP g t ≤ kernelP g' t := by
  rw [kernelP, kernelP, div_le_div_iff₀ (Choice.kernel_den_pos hg ht)
    (Choice.kernel_den_pos hg' ht)]
  linarith

theorem hazard_mono_target (hX : Regular X) (ha : Speeds a)
    (hg : g ∈ Ioo 0 1) (hg' : g' ∈ Ioo 0 1) (h : g ≤ g') (i : Fin n) (r : ℝ) :
    hazard X g a i r ≤ hazard X g' a i r := by
  apply setIntegral_mono_on (Choice.hazard_integrable (upper hX) hX hg ha i).integrableOn
    (Choice.hazard_integrable (upper hX) hX hg' ha i).integrableOn measurableSet_Icc
  intro u hu
  exact mul_le_mul_of_nonneg_right (kernelP_mono hg hg' h (T_le_one hX ha hu.1))
    (mul_nonneg (ha.1 i).le hu.1)

theorem density_mono_target (hX : Regular X) (ha : Speeds a)
    (hg : g ∈ Ioo 0 1) (hg' : g' ∈ Ioo 0 1) (h : g ≤ g') (i : Fin n) {r : ℝ} (hr : 0 ≤ r) :
    density X g a i r ≤ density X g' a i r := by
  have hp : 0 < ∏ j ∈ Finset.univ.erase i, survival X g' a j r :=
    Finset.prod_pos fun _ _ => exp_pos _
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [rival_density hX hg' ha i hr]
  refine le_trans ?_ ((rival_density hX hg ha i hr).le.trans h)
  apply mul_le_mul_of_nonneg_left _ (Choice.load_integrand (upper hX) hg ha i hr).1
  exact Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun j _ =>
    exp_le_exp.mpr (neg_le_neg (hazard_mono_target hX ha hg hg' h j r))

theorem load_mono (hX : Regular X) (ha : Speeds a)
    (hg : g ∈ Ioo 0 1) (hg' : g' ∈ Ioo 0 1) (h : g ≤ g') (i : Fin n) :
    load X g a i ≤ load X g' a i :=
  integral_mono_ae (Choice.load_integrable (upper hX) hX hg ha i)
    (Choice.load_integrable (upper hX) hX hg' ha i)
    ((drop_support hX ha i).mono fun _ hr => density_mono_target hX ha hg hg' h i hr.1)

end Sharp.FO.Big
