module

public import ProphetSecretary.Extremal
public import ProphetSecretary.Proofs.Finite.Half

/-! A sequence approaching the secretary constant, normalized to prophet value one. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology

namespace Sharp.PS.Compact

variable {n : ℕ} {X : Family n} {a : ℝ}

private def scaled (X : Family n) (a : ℝ) : Family n :=
  fun i => (X i).map (fun x => a*x)

private theorem scaled_offer (ho : ∀ i, Offer (X i)) (ha : 0 ≤ a) (i : Fin n) :
    Offer (scaled X a i) := by
  have hm : Measurable (fun x : ℝ => a*x) := measurable_const.mul measurable_id
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (ho i).1,?_,?_⟩
  · exact (ae_map_iff hm.aemeasurable measurableSet_Ici).mpr
      ((ho i).2.1.mono fun _ hx => mul_nonneg ha hx)
  · exact (integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable).mpr
      ((ho i).2.2.const_mul a)

private theorem scaled_max (ha : 0 ≤ a) (x : Fin n → ℝ) :
    IID.Finite.top 0 (fun i => a*x i) = a * IID.Finite.top 0 x := by
  induction n with
  | zero => simp [IID.Finite.top_zero]
  | succ k ih =>
    rw [IID.Finite.top_succ,IID.Finite.top_succ,ih,mul_max_of_nonneg _ _ ha]

private theorem scaled_prophet (ho : ∀ i, Offer (X i)) (ha : 0 ≤ a) :
    prophet (scaled X a) = a * prophet X := by
  have hs := scaled_offer ho ha
  have : ∀ i, IsProbabilityMeasure (scaled X a i) := fun i => (hs i).1
  have mp := measurePreserving_pi X (scaled X a) (f := fun _ x => a*x)
    (fun _ => ⟨measurable_const.mul measurable_id,rfl⟩)
  have hi := IID.Finite.top_integrable hs 0
  rw [← mp.map_eq] at hi
  change (∫ x, IID.Finite.top 0 x ∂Measure.pi (scaled X a)) =
    a * ∫ x, IID.Finite.top 0 x ∂Measure.pi X
  rw [← mp.map_eq,integral_map mp.measurable.aemeasurable hi.aestronglyMeasurable]
  simp_rw [scaled_max ha,integral_const_mul]

private theorem scaled_bellman (X : Family n) (ha : 0 ≤ a) (S : Finset (Fin n)) :
    bellman (scaled X a) S = a * bellman X S := by
  induction S using Finset.strongInductionOn
  case _ S ih =>
    rw [bellman.eq_1 (scaled X a) S,bellman.eq_1 X S,← mul_div_assoc,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : Measurable (fun x : ℝ => a*x) := measurable_const.mul measurable_id
    rw [ih _ (Finset.erase_ssubset i.property),scaled,
      integral_map (f := fun y => max y (a * bellman X (S.erase i))) hm.aemeasurable
      (measurable_id.max measurable_const).aestronglyMeasurable]
    simp_rw [← mul_max_of_nonneg _ _ ha,integral_const_mul]

private theorem normalize (hx : Valid X) :
    ∃ Y : Family n, (Valid Y ∧ prophet Y = 1) ∧ secretary Y = secretary X / prophet X := by
  have ha := (inv_pos.mpr hx.2.2).le
  have hp := scaled_prophet hx.2.1 ha
  rw [inv_mul_cancel₀ hx.2.2.ne'] at hp
  have ho := scaled_offer hx.2.1 ha
  refine ⟨_,⟨⟨hx.1,ho,hp.symm ▸ zero_lt_one⟩,hp⟩,?_⟩
  rw [Finite.secretary_eq _ ho,Finite.secretary_eq _ hx.2.1,scaled_bellman X ha,div_eq_inv_mul]

private theorem approach :
    ∃ (m : ℕ → ℕ) (X : (k : ℕ) → Family (m k)), (∀ k, Valid (X k)) ∧
      Tendsto (fun k => secretary (X k) / prophet (X k)) atTop (𝓝 c) := by
  let A := {z : ℝ | ∃ n : ℕ, ∃ X : Family n, Valid X ∧ z = secretary X / prophet X}
  have ha : A.Nonempty := by
    obtain ⟨z,X,hX,he⟩ := Finite.ratios_nonempty 1 one_pos
    exact ⟨z,1,X,hX,he⟩
  have hl : ∀ z ∈ A, c ≤ z := by
    rintro z ⟨n,X,hX,rfl⟩
    exact (Finite.c_le_psAt n hX.1).trans (Finite.psAt_le X hX)
  have hb : BddBelow A := ⟨c,fun z hz => hl z hz⟩
  have he : sInf A = c := by
    refine le_antisymm ?_ (le_csInf ha hl)
    unfold c
    refine le_csInf ⟨psAt 1,1,one_pos,rfl⟩ ?_
    rintro _ ⟨n,hn,rfl⟩
    refine le_csInf (Finite.ratios_nonempty n hn) ?_
    rintro _ ⟨X,hX,rfl⟩
    exact csInf_le hb ⟨n,X,hX,rfl⟩
  obtain ⟨u,_,hu,hmem⟩ := exists_seq_tendsto_sInf ha hb
  change ∀ k, ∃ n : ℕ, ∃ X : Family n, Valid X ∧ u k = secretary X / prophet X at hmem
  choose m X hv heq using hmem
  refine ⟨m,X,hv,?_⟩
  rw [← funext heq,← he]
  exact hu

theorem start (N : Option ℕ) (h : ∀ n, N = some n → approaching n) :
    ∃ (m : ℕ → ℕ) (X : (k : ℕ) → Family (m k)), (∀ k, Valid (X k) ∧ prophet (X k) = 1) ∧
      Tendsto (fun k => secretary (X k)) atTop (𝓝 c) ∧ ∀ n, N = some n → ∀ k, m k ≤ n := by
  have hseq : ∃ (m : ℕ → ℕ) (X : (k : ℕ) → Family (m k)), (∀ k, Valid (X k)) ∧
      Tendsto (fun k => secretary (X k) / prophet (X k)) atTop (𝓝 c) ∧
      ∀ n, N = some n → ∀ k, m k ≤ n := by
    cases N with
    | none =>
      obtain ⟨m,X,hv,ht⟩ := approach
      exact ⟨m,X,hv,ht,by simp⟩
    | some n =>
      obtain ⟨m,X,hv,ht⟩ := h n rfl
      refine ⟨m,X,fun k => (hv k).2,ht,?_⟩
      rintro _ he
      cases he
      exact fun k => (hv k).1
  obtain ⟨m,X,hv,ht,hn⟩ := hseq
  choose Y hy heq using fun k => normalize (hv k)
  exact ⟨m,Y,hy,ht.congr' (.of_forall fun k => (heq k).symm),hn⟩

end Sharp.PS.Compact
