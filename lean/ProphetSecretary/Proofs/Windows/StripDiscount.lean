module

public import ProphetSecretary.Proofs.Windows.StripChiGrid
public import ProphetSecretary.Proofs.Windows.StripDiscountGrid
public import ProphetSecretary.Proofs.Windows.StripChiMoments
public import ProphetSecretary.Proofs.Windows.StripBetween

/-! Discount from an enclosed cut and two tables of rounded moments.
The left and right intervals leave out the cell containing the argument. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Sharp.Windows.Strip.DiscountGrid
open StripDP Single WeightsMesh

variable {a : Test} {i j : ℕ} {W χ w old : ℕ → ℝ} {c D : ℝ}

def height (a : Test) (old : ℕ → ℝ) (i : ℕ) :=
  (∑ k ∈ Finset.range i, old k)/a.m

def totals (a : Test) (w old : ℕ → ℝ) (i j : ℕ) : Chi.Moments :=
  ⟨(∑ k ∈ Finset.Ico i j, w k)/a.m,
    (∑ k ∈ Finset.Ico i j, w k * (height a old k + height a old (k+1))/2)/a.m⟩

theorem moments_eq (hm : 0 < a.m) (hij : i ≤ j) (hj : j ≤ a.m) :
    Chi.moments (WeightsMesh.step a.m w) (prim a old) (a.t i) (a.t j) =
      totals a w old i j := by
  have hf := step_constant hm w
  have ha := Chi.moments_A (H := prim a old) hm hf hij hj
  have hb := Chi.moments_B hm hf (prim_affine hm old) hij hj
  have hbe : (Chi.moments (WeightsMesh.step a.m w) (prim a old) (a.t i) (a.t j)).B =
      (totals a w old i j).B := by
    refine hb.trans (congrArg (fun x : ℝ => x/a.m) (Finset.sum_congr rfl ?_))
    intro k hk
    have hk' := (Finset.mem_Ico.mp hk).2.trans_le hj
    rw [prim_node hm hk'.le,prim_node hm hk']
    rfl
  exact congrArg₂ Chi.Moments.mk ha hbe

def point (a : Test) (χ w old : ℕ → ℝ) (i j : ℕ) (c D : ℝ) (k : ℕ) :=
  χ k ≤ 0 ∨ (k < i ∧
    χ k ≤ c * max 0 (((totals a w old 0 k).gap (height a old i) +
      a.p.L (a.t j)*(totals a w old 0 k).cross (totals a w old (k+1) i))/D))

theorem cells (ha : a.valid) (hi : i ≤ a.m) (hχ : Constant a a.p.χ χ)
    (ht : ∀ k < a.m, point a χ w old i j c D k) :
    ∀ᵐ v ∂uniform, a.p.χ v ≤ 0 ∨ Chi.cell a (WeightsMesh.step a.m w)
      (prim a old) (a.t i) (a.t j) c D v := by
  apply ae_unit_nodes ha.1
  intro k hk v hv
  rw [hχ k hk _ hv]
  rcases ht k hk with h|⟨hki,h⟩
  · exact Or.inl h
  have hv' : Grid.Valid a := ⟨ha⟩
  right
  refine ⟨a.t k,a.t (k+1),(totals a w old 0 k).gap (height a old i),
    (totals a w old 0 k).cross (totals a w old (k+1) i),
    (hv'.t_unit hk.le).1,hv.1,hv.2.le,hv'.t_mono.monotone hki,?_,?_,?_⟩
  · rw [← node_zero a,moments_eq ha.1 (Nat.zero_le k) hk.le,prim_node ha.1 hi]
    exact le_rfl
  · rw [← node_zero a,moments_eq ha.1 (Nat.zero_le k) hk.le,moments_eq ha.1 hki hi]
  · rwa [hχ k hk _ hv]

theorem zero (ha : a.valid) (hχ : Constant a a.p.χ χ)
    (hs : a.star = 0) (hn : ∀ k < a.m, χ k ≤ 0) : Discount a :=
  Or.inl ⟨hs,ae_unit_nodes ha.1 fun k hk v hv => (hχ k hk v hv).trans_le (hn k hk)⟩

structure TestData (a : Test) (W χ w old : ℕ → ℝ) (i j : ℕ) (c D : ℝ) : Prop where
  order : i ≤ j
  size : j ≤ a.m
  positive : 0 < ζ a.p.U 1 (a.t j) 0
  left : (∑ k ∈ Finset.range i, 1/ζ a.p.U 1 (a.t i) (a.t k))/a.m ≤ a.star
  right : a.star ≤ (∑ k ∈ Finset.range j, 1/ζ a.p.L 1 (a.t j) (a.t (k+1)))/a.m
  denom : 1 + a.p.U (a.t i)*((∑ k ∈ Finset.range j,
    1/(ζ a.p.U 1 (a.t j) (a.t k))^2)/a.m) ≤ D
  scale : 0 ≤ c
  density : ∀ k < i, w k ∈ Icc 0 (dens a.p.L 1 (a.t i) (a.t (k+1)))
  rescale : ∀ k < i, c * old k ≤ W k
  points : ∀ k < a.m, point a χ w old i j c D k

theorem TestData.sound (d : TestData a W χ w old i j c D) (ha : a.valid)
    (hw : Constant a a.p.W W) (hχ : Constant a a.p.χ χ) : Discount a := by
  have v : Grid.Valid a := ⟨ha⟩
  have hlu : ∀ x ∈ unit, a.p.L x ≤ a.p.U x := fun x hx =>
    (ha.2.2.2.2.2.2.2.2.2.1 x hx).2
  have hu : ∀ x ∈ unit, 0 < a.p.U x := fun x hx => (v.L hx).trans_le (hlu x hx)
  have hj := v.t_unit d.size
  have hi := d.order.trans d.size
  have hm := zeta_mono v.hp.2.1.1 (fun x hx => (hu x hx).le) zero_le_one hj
  have hp : Positive a.p.U 1 (a.t j) :=
    ⟨v.hp.2.1.1,zero_le_one,hj,hu,fun x hx =>
      d.positive.trans_le (hm (left_mem_Icc.mpr hj.1) hx hx.1)⟩
  have hsub : a.t i ∈ Icc 0 (a.t j) := ⟨(v.t_unit hi).1,v.t_mono.monotone d.order⟩
  have hl := Star.positive_of_le v.hp.1.1 (fun _ hx => v.L hx) hp hlu hsub
  obtain ⟨h₁,h₂,h₃⟩ := bounds ha d.order d.size d.positive
  exact Or.inr ⟨_,_,c,D,_,_,⟨d.scale,
    (add_le_add_right (mul_le_mul_of_nonneg_left h₃ (hu _ (v.t_unit hi)).le) _).trans d.denom,
    below_grid ha hi hl hw d.density d.rescale,cells ha hi hχ d.points⟩,hsub,hj,d.positive,
    h₁.trans d.left,d.right.trans h₂⟩

end Sharp.Windows.Strip.DiscountGrid
