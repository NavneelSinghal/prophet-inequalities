module

public import ProphetSecretary.Proofs.Games.CompactSum
public import ProphetSecretary.Proofs.Games.CompactHelly
import Mathlib.Tactic.Linarith

/-! Simultaneous convergence of label tails and total counts. The
difference between the limiting count and the sum of the limiting tails
is the mass available for the independent stream. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Compact
open Game
variable {Γ : ℕ → Game} {N : Option ℕ}

private theorem subrows (h : Rows Γ N) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Rows (Γ ∘ φ) N := by
  obtain ⟨v,hv,hb⟩ := h.bound
  refine ⟨fun n => h.regular (φ n),fun n => h.finite (φ n),fun n => h.stream (φ n),
    fun k hk n => h.size k hk (φ n),h.increasing.comp hφ.monotone,
    fun x hx ε he => (h.tiny x hx ε he).mono fun _ ht n => ht (φ n),
    fun n => h.prophet (φ n),⟨v ∘ φ,hv.comp hφ.tendsto_atTop,fun n => hb (φ n)⟩,?_⟩
  obtain ⟨K,δ,hK,hδ,hb⟩ := h.counts.2
  refine ⟨fun x hx => (h.counts.1 x hx).mono (range_comp_subset_range φ (fun n => (Γ n).count x)),
    K,δ,hK,hδ,fun x hx => le_trans ?_ (hb x hx)⟩
  let f (n : ℕ) := (Γ n).count x
  have hn (n : ℕ) : 0 ≤ f n := measureReal_nonneg
  obtain ⟨a,ha⟩ := h.counts.1 x hx.1
  have hu (n : ℕ) : f n ≤ a := ha (mem_range_self n)
  have hlo : IsBoundedUnder (· ≥ ·) (map φ atTop) f :=
    isBoundedUnder_of_eventually_ge (.of_forall hn)
  have hhi : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (.of_forall hu)
  have hz : 0 ≤ limsup (f ∘ φ) atTop := by
    refine le_limsup_of_le (isBoundedUnder_of_eventually_le (.of_forall fun n => hu (φ n))) ?_
    intro b he
    obtain ⟨n,hn'⟩ := he.exists
    exact (hn (φ n)).trans hn'
  exact Real.log_le_log (add_pos_of_pos_of_nonneg one_pos hz) (add_le_add le_rfl
    (hφ.tendsto_atTop.limsup_comp_le_limsup hlo.isCoboundedUnder_le hhi))

private theorem tail_decreasing {G : Game} (h : G.bounded 1) (i : ℕ)
    {x y : ℝ} (hxy : x ≤ y) : tail G y i ≤ tail G x i := by
  by_cases hi : i ∈ G.active
  · have := (h.2.2.1 i hi).1.1
    simp only [tail,hi,ite_true]
    exact measureReal_mono (Ioi_subset_Ioi hxy)
  · simp [tail,hi]

/-- Include the constant function J as one of the Helly coordinates. -/
private def coord (Γ : ℕ → Game) : ℕ → ℕ → ℝ → ℝ
  | 0, n, _ => (Γ n).J
  | 1, n, x => (Γ n).count x
  | i+2, n, x => tail (Γ n) x i

private theorem pointwise (h : Rows Γ N) :
    ∃ (Δ : ℕ → Game) (J : ℝ) (g : ℝ → ℕ → ℝ) (u : ℝ → ℝ), Rows Δ N ∧
      Tendsto (fun n => (Δ n).J) atTop (𝓝 J) ∧
      (∀ x > 0, ∀ i, Tendsto (fun n => tail (Δ n) x i) atTop (𝓝 (g x i))) ∧
      (∀ x > 0, Tendsto (fun n => (Δ n).count x) atTop (𝓝 (u x))) := by
  have ha (i n : ℕ) : AntitoneOn (coord Γ i n) (Ioi 0) := by
    intro x hx y _ hxy
    match i with
    | 0 => exact le_rfl
    | 1 =>
      exact measureReal_mono (Ioi_subset_Ioi hxy) ((h.regular n).1.2.2.2.2.2 x hx).ne
    | j+2 => exact tail_decreasing (h.regular n).1 j hxy
  have hn (i n : ℕ) (x : ℝ) (_ : 0 < x) : 0 ≤ coord Γ i n x := by
    match i with
    | 0 => exact (h.regular n).2.2.1.le
    | 1 => exact measureReal_nonneg
    | j+2 => exact (tail_mem (h.regular n).1 x j).1
  have hb (i : ℕ) (x : ℝ) (hx : 0 < x) :
      BddAbove (range fun n => coord Γ i n x) := by
    match i with
    | 0 =>
      obtain ⟨v,hv,he⟩ := h.bound
      obtain ⟨a,ha⟩ := hv.bddAbove_range
      refine ⟨a,?_⟩
      rintro _ ⟨n,rfl⟩
      exact (he n).2.2.2.trans (ha (mem_range_self n))
    | 1 => exact h.counts.1 x hx
    | j+2 =>
      refine ⟨1,?_⟩
      rintro _ ⟨n,rfl⟩
      exact (tail_mem (h.regular n).1 x j).2
  obtain ⟨φ,g,hφ,hg⟩ := helly (coord Γ) ha hn hb
  exact ⟨Γ ∘ φ,g 0 1,fun x i => g (i+2) x,g 1,subrows h hφ,hg 0 1 one_pos,
    fun x hx i => hg (i+2) x hx,hg 1⟩

private theorem series_limit {u : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {f : ℕ → ℝ} {b : ℝ}
    (hu : ∀ n i, 0 ≤ u n i) (hs : ∀ n, HasSum (u n) (a n))
    (hf : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (f i)))
    (ha : Tendsto a atTop (𝓝 b)) : Summable f ∧ (∑' i, f i) ≤ b := by
  have hn : 0 ≤ f := fun i => ge_of_tendsto (hf i) (.of_forall fun n => hu n i)
  have hl (S : Finset ℕ) : ∑ i ∈ S, f i ≤ b :=
    le_of_tendsto_of_tendsto (tendsto_finsetSum S (fun i _ => hf i)) ha
      (.of_forall fun n => sum_le_hasSum S (fun i _ => hu n i) (hs n))
  exact ⟨summable_of_sum_le hn hl,Real.tsum_le_of_sum_le hn hl⟩

theorem extract (h : Rows Γ N) :
    ∃ (Δ : ℕ → Game) (J : ℝ) (g : ℝ → ℕ → ℝ) (r : ℝ → ℝ), Rows Δ N ∧
      Tendsto (fun n => (Δ n).J) atTop (𝓝 J) ∧
      (∀ x > 0, ∀ i, Tendsto (fun n => tail (Δ n) x i) atTop (𝓝 (g x i))) ∧
      (∀ x > 0, Tendsto (fun n => (Δ n).count x) atTop (𝓝 (r x + ∑' i, g x i))) ∧
      (∀ x > 0, Summable (g x)) ∧ AntitoneOn r (Ioi 0) ∧
      (∀ x > 0, 0 ≤ r x) ∧ (∀ k, N = some k → ∀ x > 0, r x = 0) := by
  obtain ⟨Δ,J,g,u,hΔ,hJ,hg,hu⟩ := pointwise h
  have hs (x : ℝ) (hx : 0 < x) (n : ℕ) : HasSum (tail (Δ n) x) ((Δ n).count x) := by
    simpa [hΔ.stream n] using tail_sum (hΔ.regular n).1 hx
  have hl (x : ℝ) (hx : 0 < x) : Summable (g x) ∧ (∑' i, g x i) ≤ u x :=
    series_limit (u:=fun n => tail (Δ n) x) (fun n i => (tail_mem (hΔ.regular n).1 x i).1)
      (hs x hx) (hg x hx) (hu x hx)
  let r (x : ℝ) := u x - ∑' i, g x i
  refine ⟨Δ,J,g,r,hΔ,hJ,hg,fun x hx => ?_,fun x hx => (hl x hx).1,?_,
    fun x hx => sub_nonneg.mpr (hl x hx).2,?_⟩
  · simpa only [r,sub_add_cancel] using hu x hx
  · intro x hx y hy hxy
    -- Apply the finite partial sum bound to the mass in (x,y].
    have hd := (series_limit (u:=fun n i => tail (Δ n) x i - tail (Δ n) y i)
      (fun n i => sub_nonneg.mpr (tail_decreasing (hΔ.regular n).1 i hxy))
      (fun n => (hs x hx n).sub (hs y hy n))
      (fun i => (hg x hx i).sub (hg y hy i)) ((hu x hx).sub (hu y hy))).2
    rw [(hl x hx).1.tsum_sub (hl y hy).1] at hd
    unfold r
    linarith only [hd]
  · intro k hk x hx
    have hz (i : ℕ) (hi : i ∉ Finset.range k) (n : ℕ) : tail (Δ n) x i = 0 :=
      ite_eq_right (fun ha => hi (Finset.mem_range.mpr (hΔ.size k hk n ha)))
    have he (n : ℕ) : ∑ i ∈ Finset.range k, tail (Δ n) x i = (Δ n).count x :=
      (hasSum_sum_of_ne_finset_zero (f:=tail (Δ n) x) (fun i hi => hz i hi n)).unique (hs x hx n)
    have ht := tendsto_finsetSum (Finset.range k) (fun i _ => hg x hx i)
    simp_rw [he] at ht
    unfold r
    rw [tsum_eq_sum (s:=Finset.range k) (fun i hi => tendsto_nhds_unique (hg x hx i)
      (show Tendsto (fun n => tail (Δ n) x i) atTop (𝓝 0) by
        simp_rw [hz i hi]; exact tendsto_const_nhds))]
    exact sub_eq_zero.mpr (tendsto_nhds_unique (hu x hx) ht)

end Sharp.PS.Compact
