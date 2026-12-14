module

public import ProphetSecretary.Proofs.Prices.CrossingsCDF
public import ProphetSecretary.Proofs.Prices.CrossingsExpand
public import ProphetSecretary.Proofs.Prices.MovementFirst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Endpoint cutoffs carry zero weight. For interior cutoffs, the
upper bound on the secant ending at the crossing gives the reciprocal
slope bound by taking left derivatives of the cutoff (ran.tex 441–462).
This avoids transferring an exceptional set from time to price. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Crossings
open Game PS Flow Movement
variable {G : Game} {A S T : Finset ℕ} {x y s t q : ℝ}

theorem full_lt (h : Setup G) (hA : (A : Set ℕ) = G.active) (hx : x < G.V) :
    cut G A x < 1 := by
  obtain ⟨B,hB⟩ := h.unit.1.1
  have he : G.v A 1 = G.V := by simp [Game.v,Game.subset,hA]
  have hc := (Cut.continuous_v hB h.unit.1.2.1 A) 1 (right_mem_Icc.mpr zero_le_one)
  have hc' : Tendsto (G.v A) (𝓝[<] 1) (𝓝 (G.v A 1)) :=
    hc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT zero_lt_one)
  obtain ⟨r,⟨hr,hr'⟩,hrx⟩ :=
    ((eventually_mem_nhdsWithin.and ((eventually_gt_nhds zero_lt_one).filter_mono
      (nhdsWithin_le_nhds (s := Iio (1:ℝ))))).and
        (hc'.eventually (eventually_gt_nhds (hx.trans_eq he.symm)))).exists
  exact (((facts h hA.subset x).2 r ⟨hr'.le,(show r < 1 from hr).le⟩).2 hrx.le).trans_lt hr

theorem empty_pos (h : Setup G) {a : ℝ} (ha : 0 < a)
    (hl : ∀ i ∈ G.active, ∀ᵐ y ∂G.law i, y = 0 ∨ a ≤ y) (hx : 0 < x) :
    0 < cut G (↑(∅ : Finset ℕ)) x := by
  have hS : ((∅ : Finset ℕ) : Set ℕ) ⊆ G.active := by simp
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min zero_lt_one (lt_min ha hx))
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht'
  refine ht.trans_le (((facts h hS x).2 t ⟨ht.le,ht₁.le⟩).1 ?_)
  by_contra! hle
  have hf := firstValue_ge h.unit h.zero ha (fun i hi => ⟨h.success_lt i hi,hl i hi⟩)
    hS ⟨ht,ht₁.le⟩ (min_le_left a x) ((min_le_right a x).trans hle)
  exact ht₂.not_ge (by simpa [firstValue,Movement.duration,surv] using hf)

theorem Q_le (h : Setup G) (hS : (S : Set ℕ) ⊆ G.active) : Q G S ≤ 1 :=
  Finset.prod_le_one₀ (fun i hi => sub_nonneg.mpr (h.success_lt i (hS hi)).le)
    (fun _ _ => sub_le_self _ measureReal_nonneg)

theorem weight_pos_interior (h : Setup G) (hA : (A : Set ℕ) = G.active) (hS : S ⊆ A)
    (h₀ : 0 < cut G (↑(∅ : Finset ℕ)) x) (h₁ : cut G A x < 1)
    (hw : weight A S (cut G S x) ≠ 0) : cut G S x ∈ Ioo 0 1 := by
  have hsub : (S : Set ℕ) ⊆ G.active := hA ▸ Finset.coe_subset.mpr hS
  have ht := (facts h hsub x).1
  constructor
  · rcases ht.1.eq_or_lt with he|hl
    · by_cases hse : S = ∅
      · exact hse ▸ h₀
      · exact absurd (by simp [weight,← he,zero_pow (Finset.card_ne_zero.mpr
          (Finset.nonempty_iff_ne_empty.mpr hse))] : weight A S (cut G S x) = 0) hw
    · exact hl
  · rcases ht.2.eq_or_lt with he|hl
    · by_cases hse : A.card ≤ S.card
      · exact Finset.eq_of_subset_of_card_le hS hse ▸ h₁
      · exact absurd (by simp [weight,he,zero_pow (Nat.sub_pos_of_lt (lt_of_not_ge hse)).ne'] :
          weight A S (cut G S x) = 0) hw
    · exact hl


theorem reciprocal (h : Setup G) (hS : (S : Set ℕ) ⊆ G.active) (hr : Regular G x)
    (ht : cut G S x ∈ Ioo 0 1) {p : ℝ} (hp : 0 ≤ p)
    (hu : ∀ r ∈ Ioo 0 (cut G S x),
      x - G.v S r ≤ (1-(1-Q G S)*p/2)*(cut G S x-r)) :
    1 + (1-Q G S)*p/2 ≤ deriv (cut G S) x := by
  let a := (1-Q G S)*p/2
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (sub_nonneg.mpr (Q_le h hS)) hp) (by norm_num)
  have hc := (hr S hS).hasDerivAt
  have hk : 1 ≤ (1-a) * deriv (cut G S) x := by
    refine ge_of_tendsto
      ((hasDerivAt_iff_tendsto_slope_left_right.mp hc).1.const_mul (1-a)) ?_
    have ht' : ∀ᶠ y in 𝓝[<] x, cut G S y ∈ Ioo 0 1 :=
      hc.continuousAt.continuousWithinAt.eventually (Ioo_mem_nhds ht.1 ht.2)
    filter_upwards [ht',eventually_mem_nhdsWithin] with y hy hyx
    have hy' := at_cut h hS hy
    have hlt : cut G S y < cut G S x := (mono h hS (le_of_lt hyx)).lt_of_ne fun he =>
      (show y < x from hyx).ne (hy'.symm.trans ((congrArg (G.v S) he).trans (at_cut h hS ht)))
    have hh := hu _ ⟨hy.1,hlt⟩
    rw [hy'] at hh
    rw [slope_comm,slope_def_field,← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hyx),one_mul]
    exact hh
  have hn := (mono h hS).deriv_nonneg (x := x)
  have h₁ : 1 ≤ deriv (cut G S) x := by linarith only [hk,mul_nonneg ha hn]
  change 1 + a ≤ _
  linarith only [hk,mul_le_mul_of_nonneg_left h₁ ha]

theorem density_bound (hb : CoverBound) (h : Setup G) (hA : (A : Set ℕ) = G.active)
    (hq : 0 ≤ q) (hr : Regular G x) (h₀ : 0 < cut G (↑(∅ : Finset ℕ)) x)
    (h₁ : cut G A x < 1) {δ : ℕ → ℝ} (hd : displacement G x δ)
    (hs : s ∈ Icc 0 (cut G A x)) {p : ℝ} (hp : 0 ≤ p)
    (hu : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ G.active → cut G S x ∈ Ioo 0 1 →
      ∀ r ∈ Ioo 0 (cut G S x), x - G.v S r ≤ (1-(1-Q G S)*p/2)*(cut G S x-r)) :
    q*((1+p/2)*crossing G δ s - p/2*crossing G δ 0) ≤ deriv (xiCDF G q) x := by
  have ht : ∀ S ⊆ A, s ≤ cut G S x :=
    fun _ hS => hs.2.trans (anti h hA.subset hS x)
  rw [cdf_deriv h hA q hr]
  refine (mul_le_mul_of_nonneg_left (expand hb h hA hd hs.1 ht hp) hq).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  have hSA := Finset.mem_powerset.mp hS
  have hsub : (S : Set ℕ) ⊆ G.active := hA ▸ Finset.coe_subset.mpr hSA
  by_cases hw : weight A S (cut G S x) = 0
  · simp [hw]
  have hi := weight_pos_interior h hA hSA h₀ h₁ hw
  have hw' : 0 ≤ weight A S (cut G S x) :=
    mul_nonneg (pow_nonneg hi.1.le _) (pow_nonneg (sub_nonneg.mpr hi.2.le) _)
  have hd' := reciprocal h hsub hr hi hp (hu S hsub hi)
  have hQ := Q_pos h hsub
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd'
    (mul_nonneg hw' (div_nonneg hq hQ.le)))
  field_simp
  ring

end Sharp.Prices.Crossings
