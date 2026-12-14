module

public import ProphetSecretary.Proofs.Windows.SumRank
public import ProphetSecretary.Proofs.Windows.DP

/-! The sum in win.tex:954 and the application of the finite recurrence.
All ordinary labels have nonpositive net contribution. Only the
distinguished label pays the correction for its initial constant tail. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Sum
open Variation
variable {n : ℕ} {A : System n} {a : Test} {D : Fin n} {d q β : ℝ}

private theorem ordinary (ha : A.hypotheses D d q β) (hav : a.valid) (hg : a.g = A.g)
    (hβ : a.β = β) (hc : a.covers q A.F) (hdp : a.dp false 0)
    (i : Fin n) (hi : i ≠ D) : full A a.p i - rank A a i ≤ 0 := by
  have cap : caps false q a.β (A.ρ i) := by
    simpa only [hβ,decide_eq_false hi] using ha.2.2.2.2.2.2.2.2 i
  obtain ⟨Y,u,hs,_,h⟩ := label ha.1 hav hg hc cap
  obtain ⟨v,hv,he⟩ := hs.bound
  simp only [Bool.false_eq_true,ite_false,intervalIntegral.integral_same,zero_add] at h
  exact h.trans (he.trans (Test.dp_bound hav hdp hv))

private theorem total (ha : A.hypotheses D d q β) (hav : a.valid) (hg : a.g = A.g)
    (hβ : a.β = β) (hc : a.covers q A.F) (hdp : a.dp false 0)
    {b : ℝ} (hd : a.dp true b) :
    ∃ u : Cut, u.solves (fun _ => 1) A.F a.star ∧
      (∑ i, full A a.p i) - (∑ i, rank A a i) ≤
        (∫ x in (0:ℝ)..a.star, a.p.H (u.Y x)) + b := by
  have cap : caps true q a.β (A.ρ D) := by
    simpa only [hβ,decide_true] using ha.2.2.2.2.2.2.2.2 D
  obtain ⟨Y,u,hs,hu,h⟩ := label ha.1 hav hg hc cap
  obtain ⟨v,hv,he⟩ := hs.bound
  refine ⟨u,hu,?_⟩
  rw [← Finset.sum_sub_distrib,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ D)]
  refine (add_le_of_nonpos_left (Finset.sum_nonpos (fun i hi =>
    ordinary ha hav hg hβ hc hdp i (Finset.mem_erase.mp hi).1))).trans ?_
  exact h.trans (add_le_add le_rfl (he.trans (Test.dp_bound hav hd hv)))

theorem certified_time (ha : A.hypotheses D d q β) (hav : a.certified)
    (hg : a.g = A.g) (hβ : a.β = β) (hc : a.covers q A.F)
    (hbase : A.time 1 ≤ a.baseCost + (∫ y in (0:ℝ)..1, a.p.χ y * (A.F y - a.p.L y)) -
      (∫ y in (0:ℝ)..1, a.p.W y * (1-y+y*log y)) + ∑ i, full A a.p i)
    (hdeduct : ∀ {u v : Cut}, u.solves (fun _ => 1) A.F a.star →
      v.solves (fun _ => 1) a.p.L a.star →
      (∫ x in (0:ℝ)..a.star, a.p.H (u.Y x)) ≤ (∫ x in (0:ℝ)..a.star, a.p.H (v.Y x)) -
        ∫ y in (0:ℝ)..1, a.p.χ y * (A.F y - a.p.L y)) :
    A.time 1 ≤ 1 := by
  obtain ⟨hv,_,_,hdp,b,v,hd,hv',_,ht⟩ := hav
  obtain ⟨u,hu,hs⟩ := total ha hv hg hβ hc hdp hd
  have hr := rank_total ha.1 hv
  have hk := hdeduct hu hv'
  refine le_trans ?_ (ht.trans ?_)
  · linarith only [hbase,hs,hr,hk]
  · split <;> norm_num

end Sharp.Windows.Sum
