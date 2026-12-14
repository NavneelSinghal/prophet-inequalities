module

public import ProphetSecretary.Proofs.Windows.Prefixes

/-! The ordering argument in win.tex:427–461. A label with p=1 has
zero weight. Thus each prefix used in Abel summation ends before any
certain event, and all its logarithms have strictly positive arguments. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Profile

variable {n : ℕ}

lemma ordered_sum {y b : ℝ} {E : Fn} (h : Envelope y b E)
    {z p v : Fin n → ℝ} (hz : ∀ i, z i ∈ Icc 0 (p i)) (hp : ∀ i, p i ≤ 1)
    (hv : ∀ i, Live y b E (z i) (p i) (v i))
    (hs : ∀ s : Finset (Fin n), ∑ i ∈ s, z i ≤ 1 - ∏ i ∈ s, (1-p i)) :
    ∃ σ : Order n, ∑ i, v i ≤
      ∑ i, z (σ i) * upper y b E (remaining (z ∘ σ) i) (z (σ i)) := by
  choose w hw hwp hline using fun i => h.support (hz i).1 (hz i).2 (hp i) (hv i)
  let σ := Tuple.sortDesc w
  have ho : Ordered (z ∘ σ) (p ∘ σ) (w ∘ σ) := by
    refine ⟨fun i => (hz (σ i)).1, fun i => hp (σ i), fun i => hw (σ i),
      Tuple.antitone_sortDesc w, fun i => hwp (σ i), ?_⟩
    intro s
    have hh := hs (s.image σ)
    rw [Finset.sum_image σ.injective.injOn, Finset.prod_image σ.injective.injOn] at hh
    exact hh
  refine ⟨σ, ?_⟩
  rw [← Equiv.sum_comp σ v]
  have hi (i : Fin n) := hline (σ i) _ (ho.room i) (ho.spare i)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib] at hh
  exact hh.trans (add_le_of_nonpos_right ho.weighted_nonpos)

lemma order {A : System n} {U Uc : Fn} (h : Upper A U Uc)
    (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
    ∃ σ : Order n, A.Δ y ≤ ∑ i, let z := A.mass y (σ i)
                                let r := 1-∑ j ∈ Finset.univ.filter (· < i), A.mass y (σ j)
                                z * edge A.g y U Uc r z :=
  ordered_sum (h.envelope hy) (fun i => mass_bounds h.base i y)
    (fun i => (chance_unit i y).2) (h.live hy) (subset_bound h.base y)

end Sharp.Windows.Profile
