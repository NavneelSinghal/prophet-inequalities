module

public import ProphetSecretary.FreeOrder
public import ProphetSecretary.Proofs.Finite
public import ProphetSecretary.Proofs.FO.RootAnalysis
public import ProphetSecretary.Proofs.FO.RootBounds
public import ProphetSecretary.Proofs.FO.RootData
public import ProphetSecretary.Proofs.FO.Speeds
public import ProphetSecretary.Proofs.FO.Polygon
public import ProphetSecretary.Proofs.FO.Arrival
public import ProphetSecretary.Proofs.FO.PrefixLoss
public import ProphetSecretary.Proofs.FO.Finish
public import ProphetSecretary.Proofs.FO.SmallFinish
public import ProphetSecretary.Proofs.FO.LargeData

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.FO

variable {n : ℕ}

/-- Supporting target · root -/
theorem root_spec : root ∈ Ioo (0.74544032:ℝ) 0.74544034 ∧ J root = 1 ∧
    ∀ g ∈ Ioo (0:ℝ) 1, J g = 1 → g = root := by
  apply Cert.root_of_signs
  · exact Quad.trap_sign Quad.Batch.trap_check
  · exact Quad.mid_sign Quad.Batch.mid_check

/-- fo/free-order.tex:378 · lemma arrival -/
theorem arrival (X : Family n) (hX : Regular X) (g : ℝ) (hg : g ∈ Ioo 0 1)
    (a : Fin n → ℝ) (ha : Speeds a) (h : ∀ i, load X g a i ≤ 1) :
    g * prophet X ≤ freeOrder X :=
  Arrival.arrival X hX g hg a ha h

/-- fo/free-order.tex:478 · lemma fp -/
theorem speeds (X : Family n) (hX : Regular X) (g δ : ℝ) (hg : g ∈ Ioo 0 1) (hδ : 0 < δ) :
    ∃ a : Fin n → ℝ, Speeds a ∧
      let L := load X g a
      let top := sSup (range L)
      top - (∑ i, a i * L i) ≤ δ ∧
      (∀ i j, L i ≤ L j ↔ a i ≤ a j) ∧
      ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → (∀ i j, a i < a j → w i ≤ w j) →
        top - 1 ≤ δ + (∑ i, a i*w i*(L i-1))/(∑ i, a i*w i) :=
  Choice.speeds X hX g δ hg hδ

/-- fo/free-order.tex:907 · lemma loss -/
theorem prefix_loss (X : Family n) (hX : Regular X) (a : Fin n → ℝ) (ha : Speeds a)
    (hq : q a ≤ 0.01) (r z : Grid) (A : ℕ → ℕ → ℝ)
    (hA : ∀ i ≤ r.m, ∀ j ≤ z.m, ∀ x ∈ r.cell i, ∀ y ∈ z.cell j, 0 < y → cellExpr x y ≤ A i j)
    (k j : ℕ) (hk : k < r.m) (hj : j ≤ z.m) (y : ℝ) (hy : y ∈ z.cell j)
    (ht : t₀ (r.x (k+1)) ≤ T X a y) :
    (∑ i ∈ Finset.range (k+1), (prefixMax A i z.m - prefixMax A i j) *
      (kernelP root (t₀ (r.x (i+1))) - kernelP root (t₀ (r.x i)))) ≤ slack X a r z A := by
  have hg : root ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_trans (by norm_num) root_spec.1.1, lt_trans root_spec.1.2 (by norm_num)⟩
  exact Loss.prefix_loss hX ha hg hq hA hk hj hy ht

/-- fo/free-order.tex:1617 · lemma partitionbound -/
theorem partition_bound (g : Polygon) (p : LocalScore) (T' : ℝ → ℝ)
    (hT : AntitoneOn T' (Ici 0)) (hr : MapsTo T' (Ici 0) (Icc 0 1))
    (hm : (∫ x in Ioi (0:ℝ), T' x) = 1)
    (hpre : ∀ s ≥ 0, (∫ x in (0:ℝ)..s, T' x) ≤ g.F s)
    (D : ℕ → ℝ) (h0 : D 0 = 0)
    (hD : ∀ j ≤ g.m, ∀ i < j, D i + g.S p i j ≤ D j) :
    (∫ x in Ioi (0:ℝ), p.f x (T' x)) ≤ D g.m :=
  Polygon.partition_bound_proved g p T' hT hr hm hpre D h0 hD

/-- fo/free-order.tex:586 · prop smallclockprop -/
theorem dispersed (X : Family n) (hX : Regular X) (a : Fin n → ℝ) (ha : Speeds a)
    (hq : q a ≤ 0.01) :
    (∑ i, a i * (load X root a i - 1) / (1 - 1.45*a i)) < -0.0001*q a :=
  Small.dispersed hX ha hq root_spec.1 root_spec.2.1

/-- fo/free-order.tex:597 · prop bigclockprop -/
theorem distinguished (X : Family n) (hX : Regular X) (a : Fin n → ℝ) (ha : Speeds a)
    (hq : 0.01 ≤ q a) (k : Fin n) (hk : ∀ i, a i ≤ a k) (hd : a k ≤ 0.802) :
    ∃ B ∈ Icc (2*a k) 12, (1+B)*a k*(load X root a k-1) +
      (∑ i ∈ Finset.univ.erase k, (1+2*a i)*a i*(load X root a i-1)) < -0.000004 :=
  Big.distinguished_of_cover root_spec.1 Large.cover_verified X hX a ha hq k hk hd

/-- fo/free-order.tex:113 · theorem main -/
theorem sharp_free_order :
    (∀ (n : ℕ) (X : Family n), Valid X →
      root + 3 / (10^8 * (n:ℝ)) ≤ freeOrder X / prophet X) ∧
    freeConstant = iidConstant ∧ iidConstant = root :=
  Finish.sharp_free_order_of_bounds root_spec.1 root_spec.2.1 dispersed distinguished

end Sharp.FO
