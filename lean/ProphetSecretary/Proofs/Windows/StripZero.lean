module

public import ProphetSecretary.Proofs.Windows.StripRow
import Mathlib.Tactic.NormNum

/-! Discount and prefix tests for a row, and exact cumulative weights
from the integer ordinates of the step function ω. -/

@[expose] public section
noncomputable section
open Set
namespace Sharp.Windows.Strip
open StripChord WeightsMesh

variable {p : Input} {r : Row} {i j : ℕ}

theorem Input.full_shape (p : Input) (r : Row) :
    Shape (p.full r) (scaled p.weight) (scaled p.ratio) (scaled p.omega) := by
  have h := p.shape r
  exact ⟨h.L, h.U, h.ell, h.weight, h.ratio, h.cost, h.last, h.meas⟩

theorem MeshProof.zero (h : MeshProof p r) (hs : p.starIndex = 0)
    (hχ : ∀ i < 4000, p.ratio i = 0) :
    Discount (p.full r) ∧ PrefixTest (p.full r) 0 := by
  have hz : (p.full r).star = 0 := by
    change (p.starIndex:ℝ)/4000 = 0
    simp [hs]
  refine ⟨DiscountGrid.zero h.valid (p.full_shape r).ratio hz ?_, Or.inl ⟨hz, le_rfl⟩⟩
  intro i hi
  simp [scaled, hχ i hi]

theorem MeshProof.discount (h : MeshProof p r) {w old : ℕ → ℝ} {c D : ℝ}
    (d : DiscountGrid.TestData (p.full r) (scaled p.weight) (scaled p.ratio) w old i j c D) :
    Discount (p.full r) :=
  d.sound h.valid (p.full_shape r).weight (p.full_shape r).ratio

theorem Input.omega_cell (p : Input) (r : Row) (hi : i < 4000) {x : ℝ}
    (hx : x ∈ Ico ((p.full r).t i) ((p.full r).t (i+1))) :
    (p.full r).p.ω x = (p.omega i:ℝ)/S :=
  (p.full_shape r).cost i hi x hx

theorem Input.omega_one (p : Input) (r : Row) :
    (p.full r).p.ω 1 = (p.omega 3999:ℝ)/S :=
  (p.full_shape r).last.2.2

theorem Input.b_eq (p : Input) (r : Row) (hi : i < 4000) :
    (p.full r).b i = (p.omega i:ℝ)/(4000*S) := by
  rw [WeightsMesh.b_eq (a := p.full r) (p.size r) (p.full_shape r).cost hi, scaled, div_div,
    show (p.full r).m = 4000 from rfl, mul_comm (S:ℝ)]
  norm_num

theorem Input.earlier_eq (p : Input) (r : Row) (hi : i ≤ 4000) :
    (p.full r).earlier i = ((∑ k ∈ Finset.range i, p.omega k : ℤ):ℝ)/(4000*S) := by
  rw [WeightsMesh.earlier_eq (a := p.full r) (p.size r) (p.full_shape r).cost hi,
    show (p.full r).m = 4000 from rfl]
  norm_num [scaled, ← Finset.sum_div, div_div, mul_comm (S:ℝ)]

end Sharp.Windows.Strip
