module

public import ProphetSecretary.Proofs.Prices.CrossingsData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The monomial indexed by I uses all crossings at which every label in I
is still pending. Its probability is bounded by the covering argument
applied to the remaining labels (ran.tex 464–529). -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Crossings
open Game PS Flow Movement
variable {G : Game} {A S T : Finset ℕ} {x y s t q : ℝ}

def CoverBound : Prop := ∀ (A : Finset ℕ) (u : Finset ℕ → ℝ) (δ : ℕ → ℝ)
    (_hu : ∀ S ⊆ A, u S ∈ Icc 0 1) (_hd : ∀ i ∈ A, δ i ∈ Icc 0 1)
    (_ha : ∀ S ⊆ A, ∀ T ⊆ S, u S ≤ u T)
    (_hm : ∀ S ⊆ A, ∀ i ∈ A, i ∉ S → u S - u (insert i S) ≤ δ i),
    ∏ i ∈ A, (1 - δ i) ≤ ∑ S ∈ A.powerset, weight A S (u S)

private theorem sub_union {I R : Finset ℕ} (hI : I ⊆ A) (hR : R ⊆ A \ I) :
    R ∪ I ⊆ A := Finset.union_subset (hR.trans Finset.sdiff_subset) hI

private theorem disj {I R : Finset ℕ} (hR : R ⊆ A \ I) : Disjoint R I :=
  Finset.disjoint_left.mpr fun _ hr => (Finset.mem_sdiff.mp (hR hr)).2

private theorem factor {I R : Finset ℕ} (hI : I ⊆ A) (hR : R ⊆ A \ I) (t : ℝ) :
    weight A (R ∪ I) t = t^I.card * weight (A \ I) R t := by
  unfold weight
  rw [Finset.card_union_of_disjoint (disj hR),Finset.card_sdiff_of_subset hI,
    Nat.sub_sub, Nat.add_comm I.card, pow_add]
  ring

private theorem sum_factor (A I : Finset ℕ) (hI : I ⊆ A) (f : Finset ℕ → ℝ) :
    (∑ R ∈ (A \ I).powerset, f (R ∪ I)) =
      ∑ S ∈ A.powerset with I ⊆ S, f S := by
  apply Finset.sum_bij (fun R _ => R ∪ I)
  · intro R hR
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (sub_union hI (Finset.mem_powerset.mp hR)),Finset.subset_union_right⟩
  · intro R hR T hT he
    have hu := disj (Finset.mem_powerset.mp hR)
    have hv := disj (Finset.mem_powerset.mp hT)
    simpa [Finset.union_sdiff_cancel_right hu,Finset.union_sdiff_cancel_right hv] using
      congrArg (· \ I) he
  · intro S hS
    obtain ⟨hS',hIS⟩ := Finset.mem_filter.mp hS
    exact ⟨S \ I,Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff
      (Finset.mem_powerset.mp hS') (Finset.Subset.refl _)),Finset.sdiff_union_of_subset hIS⟩
  · exact fun _ _ => rfl

theorem pending_bound (hb : CoverBound) (h : Setup G) (hA : (A : Set ℕ) = G.active)
    {δ : ℕ → ℝ} (hd : displacement G x δ) (hs : 0 ≤ s)
    (ht : ∀ S ⊆ A, s ≤ cut G S x) {I : Finset ℕ} (hI : I ⊆ A) :
    s^I.card * (∏ i ∈ A \ I, (1-δ i)) ≤
      ∑ S ∈ A.powerset with I ⊆ S, weight A S (cut G S x) := by
  have act {i : ℕ} (hi : i ∈ A \ I) : i ∈ G.active := hA ▸ (Finset.mem_sdiff.mp hi).1
  have sub {R : Finset ℕ} (hR : R ⊆ A \ I) : (↑(R ∪ I) : Set ℕ) ⊆ G.active :=
    hA ▸ Finset.coe_subset.mpr (sub_union hI hR)
  have hc := hb (A \ I) (fun R => cut G (↑(R ∪ I) : Set ℕ) x) δ
    (fun _ hR => (facts h (sub hR) x).1) (fun _ hi => (hd _ (act hi)).1)
    (fun _ hR _ hT => anti h (sub hR) (Finset.union_subset_union hT (Finset.Subset.refl _)) x)
    (by
      intro R hR i hi hn
      simp only [Finset.insert_union,Finset.coe_insert]
      exact (hd i (act hi)).2 _ (sub hR) fun hi' =>
        (Finset.mem_union.mp hi').elim hn (Finset.mem_sdiff.mp hi).2)
  rw [← sum_factor _ _ hI (fun S => weight A S (cut G S x))]
  refine (mul_le_mul_of_nonneg_left hc (pow_nonneg hs I.card)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro R hR
  have hR' := Finset.mem_powerset.mp hR
  rw [factor hI hR']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs (ht _ (sub_union hI hR')) _)
    (mul_nonneg (pow_nonneg (facts h (sub hR') x).1.1 _)
      (pow_nonneg (sub_nonneg.mpr (facts h (sub hR') x).1.2) _))


private def odds (G : Game) (i : ℕ) := success G i / (1 - success G i)

private def coef (G : Game) (p : ℝ) (I : Finset ℕ) :=
  (1+p/2) * (∏ i ∈ I, odds G i) - if I = ∅ then p/2 else 0

private theorem coef_nonneg (h : Setup G) {p : ℝ} (hp : 0 ≤ p) {I : Finset ℕ}
    (hI : (I : Set ℕ) ⊆ G.active) : 0 ≤ coef G p I := by
  by_cases hi : I = ∅
  · simp [coef,hi]
  rw [coef,ite_eq_right hi,sub_zero]
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i hi' =>
    div_nonneg measureReal_nonneg (sub_nonneg.mpr (h.success_lt _ (hI hi')).le))

private theorem coef_sum (h : Setup G) (hS : (S : Set ℕ) ⊆ G.active) (p : ℝ) :
    ∑ I ∈ S.powerset, coef G p I = (1+p/2) / Q G S - p/2 := by
  unfold coef
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.prod_one_add,
    Finset.sum_ite_eq',ite_eq_left (by simp),div_eq_mul_inv _ (Q G S),Q,← Finset.prod_inv_distrib]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  unfold odds
  have hn := sub_pos.mpr (h.success_lt _ (hS hi))
  field_simp
  ring

private theorem crossing_sum (hA : (A : Set ℕ) = G.active) (δ : ℕ → ℝ) (s : ℝ) :
    crossing G δ s = ∑ I ∈ A.powerset,
      (∏ i ∈ I, odds G i) * s^I.card * (∏ i ∈ A \ I, (1-δ i)) := by
  unfold crossing
  rw [← hA]
  refine (A.tprod_subtype (fun i => 1-δ i+odds G i*s)).trans ?_
  simp only [add_comm (1 - δ _),Finset.prod_add,Finset.prod_mul_distrib,Finset.prod_const]

private theorem diff_sum (hA : (A : Set ℕ) = G.active) (δ : ℕ → ℝ) (p s : ℝ) :
    (1+p/2)*crossing G δ s - p/2*crossing G δ 0 =
      ∑ I ∈ A.powerset, coef G p I * (s^I.card * ∏ i ∈ A \ I, (1-δ i)) := by
  rw [crossing_sum hA,crossing_sum hA,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I hI => ?_
  by_cases he : I = ∅
  · simp [he,coef]
    ring
  · rw [coef,ite_eq_right he,zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr he))]
    ring

theorem expand (hb : CoverBound) (h : Setup G) (hA : (A : Set ℕ) = G.active)
    {δ : ℕ → ℝ} (hd : displacement G x δ) (hs : 0 ≤ s)
    (ht : ∀ S ⊆ A, s ≤ cut G S x) {p : ℝ} (hp : 0 ≤ p) :
    (1+p/2)*crossing G δ s - p/2*crossing G δ 0 ≤
      ∑ S ∈ A.powerset, ((1+p/2) / Q G S - p/2) * weight A S (cut G S x) := by
  rw [diff_sum hA]
  calc
    _ ≤ ∑ I ∈ A.powerset, ∑ S ∈ A.powerset with I ⊆ S,
        coef G p I * weight A S (cut G S x) := by
      refine Finset.sum_le_sum fun I hI => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (pending_bound hb h hA hd hs ht (Finset.mem_powerset.mp hI))
        (coef_nonneg h hp (hA ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hI)))
    _ = ∑ S ∈ A.powerset, ∑ I ∈ S.powerset, coef G p I * weight A S (cut G S x) := by
      apply Finset.sum_comm'
      intro I S
      simp only [Finset.mem_filter,Finset.mem_powerset]
      exact ⟨fun h' => ⟨h'.2.2,h'.2.1⟩,fun h' => ⟨h'.1.trans h'.2,h'.2,h'.1⟩⟩
    _ = _ := by
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [← Finset.sum_mul,coef_sum h (hA ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hS))]

end Sharp.Prices.Crossings
