module

public import ProphetSecretary.Extremal
import Mathlib.Topology.Sequences

/-! Simultaneous pointwise extraction for countably many sequences of
decreasing functions on the positive half-line. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Classical Topology

namespace Sharp.PS.Compact

private theorem on_countable (f : ℕ → ℕ → ℝ → ℝ)
    (hn : ∀ i n x, 0 < x → 0 ≤ f i n x)
    (hb : ∀ i x, 0 < x → BddAbove (range fun n => f i n x))
    (D : Set ℝ) (hc : D.Countable) (hd : D ⊆ Ioi 0) (φ : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i, ∀ x ∈ D,
      ∃ l : ℝ, Tendsto (fun n => f i (φ (ψ n)) x) atTop (𝓝 l) := by
  have : Countable D := hc.to_subtype
  let U (p : ℕ × D) := (hb p.1 p.2 (hd p.2.2)).choose
  let F (n : ℕ) (p : ℕ × D) := f p.1 (φ n) p.2
  have hK : IsCompact {v : ℕ × D → ℝ | ∀ p, v p ∈ Icc 0 (U p)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have he (n : ℕ) (p : ℕ × D) : F n p ∈ Icc 0 (U p) :=
    ⟨hn _ _ _ (hd p.2.2),(hb p.1 p.2 (hd p.2.2)).choose_spec (mem_range_self (φ n))⟩
  obtain ⟨v,_,ψ,hψ,hv⟩ := hK.tendsto_subseq (x := F) he
  exact ⟨ψ,hψ,fun i x hx => ⟨v (i,⟨x,hx⟩),tendsto_pi_nhds.mp hv (i,⟨x,hx⟩)⟩⟩

theorem helly (f : ℕ → ℕ → ℝ → ℝ)
    (ha : ∀ i n, AntitoneOn (f i n) (Ioi 0))
    (hn : ∀ i n x, 0 < x → 0 ≤ f i n x)
    (hb : ∀ i x, 0 < x → BddAbove (range fun n => f i n x)) :
    ∃ (φ : ℕ → ℕ) (g : ℕ → ℝ → ℝ), StrictMono φ ∧ ∀ i x, 0 < x →
      Tendsto (fun n => f i (φ n) x) atTop (𝓝 (g i x)) := by
  let D := range (fun q : ℚ => (q : ℝ)) ∩ Ioi 0
  obtain ⟨φ,hφ,hD⟩ := on_countable f hn hb D
    ((countable_range _).mono inter_subset_left) inter_subset_right id
  let u (i : ℕ) (x : ℝ) (n : ℕ) := f i (φ n) x
  have hu (i : ℕ) (x : ℝ) (hx : 0 < x) : IsBoundedUnder (· ≤ ·) atTop (u i x) := by
    obtain ⟨a,ha⟩ := hb i x hx
    exact isBoundedUnder_of_eventually_le (.of_forall fun n => ha (mem_range_self (φ n)))
  have hl (i : ℕ) (x : ℝ) (hx : 0 < x) : IsBoundedUnder (· ≥ ·) atTop (u i x) :=
    isBoundedUnder_of_eventually_ge (.of_forall fun n => hn i (φ n) x hx)
  -- A rational between two points separates their intervals of possible limits.
  have sep (i : ℕ) (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
      limsup (u i y) atTop ≤ liminf (u i x) atTop := by
    obtain ⟨q,hxq,hqy⟩ := exists_rat_btwn hxy
    have hq := hx.trans hxq
    have hy := hx.trans hxy
    obtain ⟨l,ht⟩ := hD i q ⟨⟨q,rfl⟩,hq⟩
    change Tendsto (u i q) atTop (𝓝 l) at ht
    calc
      _ ≤ limsup (u i q) atTop := limsup_le_limsup
        (.of_forall fun n => ha i (φ n) hq hy hqy.le)
        (hl i y hy).isCoboundedUnder_le ht.isBoundedUnder_le
      _ = liminf (u i q) atTop := ht.limsup_eq.trans ht.liminf_eq.symm
      _ ≤ _ := liminf_le_liminf (.of_forall fun n => ha i (φ n) hx hq hxq.le)
        ht.isBoundedUnder_ge (hu i x hx).isCoboundedUnder_ge
  let E (i : ℕ) := {x : ℝ | 0 < x ∧ liminf (u i x) atTop < limsup (u i x) atTop}
  have he (i : ℕ) : (E i).Countable := by
    have hp : (E i).PairwiseDisjoint fun x => Ioo (liminf (u i x) atTop) (limsup (u i x) atTop) := by
      intro x hx y hy hne
      refine disjoint_left.mpr fun z hz hz' => ?_
      rcases lt_or_gt_of_ne hne with hxy|hyx
      · exact (sep i x y hx.1 hxy).not_gt (hz.1.trans hz'.2)
      · exact (sep i y x hy.1 hyx).not_gt (hz'.1.trans hz.2)
    exact hp.countable_of_isOpen (fun _ _ => isOpen_Ioo) (fun _ hx => nonempty_Ioo.mpr hx.2)
  obtain ⟨ψ,hψ,hE⟩ := on_countable f hn hb (⋃ i, E i) (countable_iUnion he)
    (iUnion_subset fun _ _ hx => hx.1) φ
  refine ⟨φ ∘ ψ,fun i x => limsup (u i x ∘ ψ) atTop,hφ.comp hψ,?_⟩
  intro i x hx
  have hc : ∃ l : ℝ, Tendsto (u i x ∘ ψ) atTop (𝓝 l) := by
    by_cases h : x ∈ E i
    · exact hE i x (mem_iUnion_of_mem i h)
    have hle : limsup (u i x) atTop ≤ liminf (u i x) atTop :=
      le_of_not_gt fun hlt => h ⟨hx,hlt⟩
    exact ⟨_,(tendsto_of_le_liminf_of_limsup_le le_rfl hle (hu i x hx)
      (hl i x hx)).comp hψ.tendsto_atTop⟩
  obtain ⟨l,ht⟩ := hc
  change Tendsto (u i x ∘ ψ) atTop (𝓝 (limsup (u i x ∘ ψ) atTop))
  rw [ht.limsup_eq]
  exact ht

end Sharp.PS.Compact
