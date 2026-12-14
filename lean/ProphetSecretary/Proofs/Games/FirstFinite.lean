module

public import ProphetSecretary.Proofs.Games.FirstFiniteCompare
public import ProphetSecretary.Proofs.Games.FirstProduct
public import ProphetSecretary.Proofs.Games.FirstReachLaw

/-! Finite-label case of the second identity of Lemma lem:first in
ps/cap.tex. Every rejection decreases the horizon and can only remove
labels, so B stays below d in all continuation games. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.First
open Game Next

variable {E : Normal} {B : ℝ}

namespace FiniteStep

theorem rest_eq (G : Game) (S : Set ℕ) (s : ℝ) {e : Event} (ht : e.1 ∈ Ioo (0:ℝ) 1) :
    rest (G.subset S s) e = G.subset {i ∈ S | i+1 ≠ source e} ((1-e.1)*s) := by
  simp only [rest,Game.subset,without,inter_univ,ENNReal.ofReal_mul (sub_nonneg.mpr ht.2.le),
    mul_smul,mul_assoc]
  congr 1
  ext i
  simp [and_assoc]
  exact fun hi _ _ => hi

theorem truncate (h : E.G.finiteUnit) (hd : 0 ≤ E.d) (hν : ∀ᵐ y ∂E.G.ν, E.d ≤ y)
    (formula : ∀ S ⊆ E.G.active, ∀ s ∈ Ioc (0:ℝ) 1,
      (∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) →
      let F := E.G.subset S s
      F.value firstPositive-E.d = (E.generating S s 1)⁻¹*(E.B S s-E.d))
    (hB : E.G.bounded B) (n : ℕ) :
    ∀ S ⊆ E.G.active, ∀ s ∈ Ioc (0:ℝ) 1,
      (∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) →
      S.Finite → E.B S s ≤ E.d →
      let F := E.G.subset S s
      ENNReal.ofReal F.V ≤ mean F (bound F (B+1) n) := by
  induction n with
  | zero =>
    intro S hS s hs _ ha _ F
    have := subset_finite h S s
    have hJ : F.J = s := by simp [F,Game.subset,h.2.1]
    exact initial (bounded_subset hB S (Ioc_subset_Icc_self hs)) h.1.2.1
      (ha.subset inter_subset_right) (measure_lt_top _ _) (add_le_add le_rfl (hJ.le.trans hs.2))
  | succ n ih =>
    intro S hS s hs hl ha hbound F
    have hs' := Ioc_subset_Icc_self hs
    have := subset_finite h S s
    have hf : F.bounded B := bounded_subset hB S hs'
    have hb : F.bonus = 0 := h.1.2.1
    have hj : 0 < F.J := mul_pos hs.1 (h.2.1.symm ▸ one_pos)
    have hfin : F.active.Finite := ha.subset inter_subset_right
    have hc : F.finiteCount := (E.G.intensity_subset S hs' _).trans_lt h.2.2
    have hr : F.ν univ < ⊤ := measure_lt_top _ _
    have hm (j : ℕ) (hj : j ∈ F.indices) : ∀ᵐ y ∂F.marks j, y = 0 ∨ E.d ≤ y := by
      cases j with
      | zero => exact Measure.ae_smul_measure (hν.mono fun _ hy => Or.inr hy) _
      | succ i =>
        have hi : i ∈ F.active := by simpa [indices] using hj
        exact (hl i hi.2).2
    rw [← mean_optimal hf hb hj hr]
    refine compare_marks hf hfin hr (obs_reward (Cut.legal_opt hf hb hj) 0)
      (bound_obs (legal_firstPositive hf hc) _ _) ?_ hm ?_
    · simp [Next.reward,bound,eligible]
    intro e _ he hx
    let T := {i ∈ S | i+1 ≠ source e}
    let t := (1-e.1)*s
    have hT : T ⊆ S := fun _ hi => hi.1
    have ht : t ∈ Ioc (0:ℝ) s :=
      ⟨mul_pos (sub_pos.mpr he.2) hs.1,mul_le_of_le_one_left hs.1.le (sub_le_self 1 he.1.le)⟩
    have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hs.2⟩
    have hl' := fun i hi => hl i (hT hi)
    have hsmall := (B_mono h hS hs hd hν hl hT ht).trans hbound
    have heq : rest F e = E.G.subset T t := rest_eq _ S s he
    refine post_compare hf hb hj hfin hr hd he hx ?_ ?_
    · rw [heq]
      have := subset_finite h T t
      have hF := bounded_subset hB T (Ioc_subset_Icc_self ht')
      have hC : (E.G.subset T t).finiteCount :=
        (E.G.intensity_subset T (Ioc_subset_Icc_self ht') _).trans_lt h.2.2
      rw [first_mean hF h.1.2.1 (measure_lt_top _ _) (legal_firstPositive hF hC)]
      apply ENNReal.ofReal_le_ofReal
      rw [← sub_nonpos,formula T (hT.trans hS) t ht' hl']
      have hg := (generating_bounds h (hT.trans hS) ht' hl' ⟨zero_le_one,le_refl 1⟩).1
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (zero_le_one.trans hg))
        (sub_nonpos.mpr hsmall)
    · rw [heq]
      exact ih T (hT.trans hS) t ht' hl' (ha.subset hT) hsmall

end FiniteStep

theorem finite_optimal (h : E.G.finiteUnit) (hd : 0 ≤ E.d) (hν : ∀ᵐ y ∂E.G.ν, E.d ≤ y)
    (formula : ∀ S ⊆ E.G.active, ∀ s ∈ Ioc (0:ℝ) 1,
      (∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) →
      let F := E.G.subset S s
      F.value firstPositive-E.d = (E.generating S s 1)⁻¹*(E.B S s-E.d)) :
    ∀ S ⊆ E.G.active, ∀ s ∈ Ioc (0:ℝ) 1,
      (∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) →
      S.Finite → E.B S s ≤ E.d →
      let F := E.G.subset S s
      F.V ≤ F.value firstPositive := by
  intro S hS s hs hl ha hbound F
  obtain ⟨B,hB⟩ := h.1.1
  have := subset_finite h S s
  have hf : F.bounded B := bounded_subset hB S (Ioc_subset_Icc_self hs)
  have hc : F.finiteCount := (E.G.intensity_subset S (Ioc_subset_Icc_self hs) _).trans_lt h.2.2
  have hr : F.ν univ < ⊤ := measure_lt_top _ _
  have hb : F.bonus = 0 := h.1.2.1
  have hn : 0 ≤ F.value firstPositive := integral_nonneg_of_ae (score_nonneg_ae hf hb firstPositive)
  apply (ENNReal.ofReal_le_ofReal_iff hn).mp
  have ht := (allowance_limit hf (ha.subset inter_subset_right) hr (B+1)).const_add
    (ENNReal.ofReal (F.value firstPositive))
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  refine .of_forall fun n => ?_
  rw [← FiniteStep.first_mean hf hb hr (legal_firstPositive hf hc),← FiniteStep.mean_bound]
  exact FiniteStep.truncate h hd hν formula hB n S hS s hs hl ha hbound

end Sharp.PS.First
