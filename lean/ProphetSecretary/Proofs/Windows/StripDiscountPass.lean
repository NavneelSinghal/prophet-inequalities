module

public import ProphetSecretary.Proofs.Windows.StripDiscountData
public import ProphetSecretary.Proofs.Windows.StripDiscountSums

/-! Final per-cell comparison of the discounted ratio with the kernel.
The two exact moments are obtained from the supplied integer ordinates. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.Strip.GridCost.DiscountTable
open StripChord WeightsMesh StripDP

def pointOK (d : DiscountTable) (p : Input) (k : ℕ) :=
  decide (p.ratio k ≤ 0) || (decide (k < d.i) &&
    let al := momLeft d.w 0 k
    let bl := momRight d.w d.old 0 k
    let ar := momLeft d.w (k+1) d.i
    let br := momRight d.w d.old (k+1) d.i
    let gap := al*height d.old d.i-bl
    let cross := al*br-bl*ar
    decide (q p.ratio k ≤ d.scale * max 0 ((gap+q p.d.L d.j*cross)/d.denom)))

theorem verified {d : DiscountTable} {p : Input} {r : Row}
    (h : d.Bounds p) (hc : Span (d.pointOK p) 0 4000) (ha : (p.full r).valid) :
    Discount (p.full r) := by
  apply h.sound ha
  intro k hk
  have he := hc k (Nat.zero_le _) hk
  simp only [pointOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at he
  rcases he with he | ⟨hl,he⟩
  · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast he) S_pos.le)
  refine Or.inr ⟨hl,?_⟩
  have hlo : (p.full r).p.L ((p.full r).t d.j) = (q p.d.L d.j:ℝ) :=
    (p.left r d.j).trans (q_cast p.d.L d.j).symm
  rw [totals_cast p r _ _ (Nat.zero_le _),totals_cast p r _ _ hl,
    height_cast,hlo,← q_cast]
  have hu := (Rat.cast_le (K:=ℝ)).mpr he
  push_cast at hu
  exact hu

end Sharp.Windows.Strip.GridCost.DiscountTable
