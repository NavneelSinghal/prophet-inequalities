module

public import ProphetSecretary.Proofs.FO.DistinguishedIntercept
public import ProphetSecretary.Proofs.FO.DistinguishedTau

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Large
open Big

namespace Constants

lemma cost_eq (B d : ℕ) {c : ℕ} (hc : c ≤ scale) :
    (B*d*(scale^2-c*A) : ℕ)/(one:ℝ) =
      (B/(scale:ℝ))*(d/(scale:ℝ))*(1-c/(scale:ℝ)*(A/(scale:ℝ))) := by
  rw [Nat.cast_mul,Nat.cast_mul,base_cast hc,one_eq]
  have := spos
  field_simp

lemma gap_cast {K D B d c M : ℕ} (hc : c ≤ scale)
    (h : 10^6 * (K + D) + 4*one + 1 ≤ 10^6 * (one + B*d*(scale^2-c*A) + M)) :
    (D:ℝ)/one + (K:ℝ)/one - 1 -
      (B/(scale:ℝ))*(d/(scale:ℝ))*(1-c/(scale:ℝ)*(A/(scale:ℝ))) - (M:ℝ)/one <
      -0.000004 := by
  have hh : (10:ℝ)^6 * (K+D:ℝ) + 4*one <
      10^6*((one:ℝ)+(B*d*(scale^2-c*A):ℕ)+M) := by
    exact_mod_cast (show 10^6 * (K+D) + 4*one < 10^6 * (one+B*d*(scale^2-c*A)+M) from h)
  rw [← cost_eq B d hc]
  have := one_pos
  field_simp
  linarith only [hh]

end Constants

open Constants in
/-- Correctness of the constant term in the partition certificate. The
suffix D₀ is a bound for the full partition. The forward budget at node
j equals the difference between the first and jth suffix values. -/
theorem constCheck_sound (N : ℕ → Node) (g : Polygon) (d v B c : ℕ)
    (hx : ∀ i ≤ g.m, g.x i = (N i).x/(scale:ℝ)) (hd : d < scale)
    (hc : 0 < c) (hc' : c ≤ scale) (check : constCheck N g.m d v B c = true) :
    ∃ p : LocalScore, p.a = 0.74544034 ∧ p.B = B/(scale:ℝ) ∧ p.cost = c/(scale:ℝ) ∧
      compactY p ∧ (∀ i ≤ g.m, (N i).P/(scale:ℝ)^2 = nodeP p (g.x i)) ∧
      0 ≤ tau p (d/(scale:ℝ)) (v/(scale:ℝ)) ∧
      (((N 0).D:ℝ) - (N g.m).D)/one + interceptInt p p.B - 1 -
        p.B*(d/(scale:ℝ))*(1-p.cost*p.a) -
        tau p (d/(scale:ℝ)) (v/(scale:ℝ))*(v/(scale:ℝ)) < -0.000004 := by
  simp only [constCheck,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at check
  obtain ⟨⟨⟨⟨hend,-⟩,h⟩,hi⟩,gap⟩ := check
  let s := stepScore g N B c h hc hc'
  have τ := tau_lower hx h hc hc' hd hi
  refine ⟨s.score,target_eq,rfl,rfl,s.compact,nodeP_cast hx h hc hc',
    (div_nonneg (Nat.cast_nonneg _) one_pos.le).trans τ,?_⟩
  rw [hend,Nat.cast_zero,sub_zero]
  have b := gap_cast hc' gap
  have k := K_upper hx h hc hc'
  have m := tau_floor _ v τ
  change ((N 0).D:ℝ)/one + interceptInt s.score (B/(scale:ℝ)) - 1 -
      (B/(scale:ℝ))*(d/(scale:ℝ))*(1-c/(scale:ℝ)*(A/(scale:ℝ))) -
      tau s.score (d/(scale:ℝ)) (v/(scale:ℝ))*(v/(scale:ℝ)) < _
  exact lt_of_le_of_lt (sub_le_sub (sub_le_sub (sub_le_sub
    (add_le_add_right k _) le_rfl) le_rfl) m) b

end Sharp.FO.Large
