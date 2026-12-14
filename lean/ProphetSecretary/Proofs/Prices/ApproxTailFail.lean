module

public import ProphetSecretary.Proofs.Prices.ApproxData
public import ProphetSecretary.Proofs.Prices.ApproxFailure

/-! The omitted labels and their single replacement have the same
probability of all failing. This gives a uniform bound along any clock path. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Approx
open Game PS

variable {E : Normal} {G : Game} {B : ℝ} {S T : Set ℕ}

private def noneProb (G : Game) (S : Set ℕ) := ∏' i : S, (G.law i).real {0}

private theorem none_mem (h : G.bounded B) (hS : S ⊆ G.active) :
    noneProb G S ∈ Icc (0:ℝ) 1 := by
  have hp := factor_prod h hS
  refine ⟨ge_of_tendsto hp (.of_forall fun _ =>
    Finset.prod_nonneg fun i _ => (factor_bounds h hS i).1),?_⟩
  refine le_of_tendsto hp (.of_forall fun a => ?_)
  simpa using Finset.prod_le_prod₀ (s := a) (fun i _ => (factor_bounds h hS i).1)
    (fun i _ => (factor_bounds h hS i).2)

private theorem none_anti (h : G.bounded B) (hT : T ⊆ G.active) (hS : S ⊆ T) :
    noneProb G T ≤ noneProb G S := by
  refine le_of_tendsto_of_tendsto (factor_prod h hT) (factor_prod h (hS.trans hT))
    (.of_forall fun a => Finset.prod_le_prod₀ (fun i _ => (factor_bounds h hT i).1) ?_)
  intro i _
  by_cases hi : i ∈ S
  · simp [factor,hi,hS hi]
  · simpa [factor,hi] using (factor_bounds h hT i).2

private theorem none_union (h : G.bounded B) (hS : S ⊆ G.active) (hT : T ⊆ G.active)
    (hd : Disjoint S T) :
    noneProb G (S ∪ T) = noneProb G S * noneProb G T := by
  have hp := (factor_prod h hS).mul (factor_prod h hT)
  have he : (fun i => factor G S i * factor G T i) = factor G (S ∪ T) := by
    funext i
    by_cases hi : i ∈ S
    · simp [factor,hi,disjoint_left.mp hd hi]
    · by_cases ht : i ∈ T <;> simp [factor,hi,ht]
  rw [he] at hp
  exact (factor_prod h (union_subset hS hT)).unique hp

private theorem none_max (h : G.bounded B) (hν : G.ν = 0) :
    noneProb G G.active = (G.sample.map G.M).real {0} := by
  have hp := fail_full h (by simp [positiveMarks,hν])
  simp [fail,hν] at hp
  refine hp.trans (measureReal_congr ?_)
  have ha : ∀ᵐ x ∂G.sample.map G.M, 0 ≤ x :=
    (ae_map_iff G.measurable_M.aemeasurable measurableSet_Ici).mpr (.of_forall G.M_nonneg)
  exact ha.mono fun _ hx => ⟨fun h => le_antisymm h hx,fun h => (mem_singleton_iff.mp h).le⟩

private theorem tail_none_eq (h : E.valid) (n : ℕ) :
    noneProb E.ordinary (E.ordinary.active ∩ Ioi n) =
      ((tail E n).sample.map (tail E n).M).real {0} := none_max (tail_bound h n) rfl

theorem tail_none_limit (h : E.valid) :
    Tendsto (fun n => ((tail E n).sample.map (tail E n).M).real {0}) atTop (𝓝 1) := by
  let G := E.ordinary
  let A := G.active
  have hb : G.bounded E.G.V := ordinary_bound h
  have hq : 0 < E.q := h.2.2.2.2.2.2.2.2.2.2.1.1
  have hp : 0 < noneProb G A := by
    have he : fail G A 1 = E.q := by
      rw [fail_full hb (positive h),measureReal_def,Measure.map_apply G.measurable_M
        measurableSet_Iic]
      refine measureReal_congr (.of_forall fun w => ?_)
      exact ⟨fun hw => le_antisymm hw (G.M_nonneg w),fun hw => le_of_eq hw⟩
    rw [← he,fail] at hq
    exact pos_of_mul_pos_right hq (exp_pos _).le
  let P (n : ℕ) := noneProb G (A ∩ Iic n)
  have he (n : ℕ) : P n * ((tail E n).sample.map (tail E n).M).real {0} = noneProb G A := by
    unfold P
    rw [← tail_none_eq h]
    change noneProb G (A ∩ Iic n) * noneProb G (A ∩ Ioi n) = _
    have hd : Disjoint (A ∩ Iic n) (A ∩ Ioi n) :=
      disjoint_left.mpr fun i hi hi' => (not_lt.mpr (show i ≤ n from hi.2)) hi'.2
    rw [← none_union hb inter_subset_left inter_subset_left hd]
    rw [← inter_union_distrib_left,Iic_union_Ioi,inter_univ]
  have ht : Tendsto P atTop (𝓝 (noneProb G A)) := by
    refine ((factor_prod hb (Subset.refl _)).tendsto_prod_nat.comp
      (tendsto_add_atTop_nat 1)).congr' (.of_forall fun n => ?_)
    change (∏ i ∈ Finset.range (n+1), factor G A i) = P n
    have hh := factor_prod hb (show A ∩ Iic n ⊆ G.active from inter_subset_left)
    rw [← show noneProb G (A ∩ Iic n) = P n from rfl,noneProb,← hh.tprod_eq,
      tprod_eq_prod (s := Finset.range (n+1))]
    · exact Finset.prod_congr rfl fun i hi => by
        by_cases hm : i ∈ A <;> simp [factor,hm,Nat.le_of_lt_succ (Finset.mem_range.mp hi)]
    · intro i hi
      have hi' : ¬ i ≤ n := fun h' => hi (Finset.mem_range.mpr (Nat.lt_succ_of_le h'))
      simp [factor,hi']
  have hu := (tendsto_const_nhds (x := noneProb G A)).div ht hp.ne'
  rw [div_self hp.ne'] at hu
  refine hu.congr' ?_
  filter_upwards [ht.eventually (lt_mem_nhds hp)] with n hn
  exact (div_eq_iff (ne_of_gt hn)).mpr (by rw [mul_comm,he])

theorem fail_tail (h : E.valid) (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) (w : Sample) :
    |fail ((base E n).addStream E.ordinary.ν) ((base E n).pending w (1-s)) s -
      probLeft E.ordinary s w| ≤ 1 - ((tail E n).sample.map (tail E n).M).real {0} := by
  let G := E.ordinary
  let F := base E n
  let S := G.pending w (1-s)
  let T := F.pending w (1-s)
  let H := S ∩ Iic n
  let R := G.active ∩ Ioi n
  let q := ((tail E n).sample.map (tail E n).M).real {0}
  let P := noneProb G H
  have hg : G.bounded E.G.V := ordinary_bound h
  have hf : F.bounded E.G.V := base_bound h n
  have hS : S ⊆ G.active := fun _ hi => hi.1
  have hT : T ⊆ F.active := fun _ hi => hi.1
  have hH : H ⊆ G.active := inter_subset_left.trans hS
  have hHT : H ⊆ T := fun _ hi => ⟨Or.inr ⟨hi.1.1,hi.2⟩,hi.1.2⟩
  have hH' : H ⊆ F.active := hHT.trans hT
  have hR : R ⊆ G.active := inter_subset_left
  have h0 : {0} ⊆ F.active := singleton_subset_iff.mpr (Or.inl rfl)
  have he : noneProb F H = P := by
    refine tprod_congr fun i => ?_
    have hn : i.val ≠ 0 := fun hi => no_zero E (hi ▸ hH i.property)
    simp only [F,G,base,Function.update_of_ne hn]
  have hq : noneProb G R = q := tail_none_eq h n
  have hq' : noneProb F {0} = q := by
    have hh := factor_prod hf h0
    unfold noneProb
    rw [← hh.tprod_eq,tprod_eq_prod (s := {0}) (fun i hi => by
      simp [factor,show i ≠ 0 by simpa using hi])]
    simp [F,base,factor,q]
  have hlow : P*q ≤ noneProb G S := by
    have hd : Disjoint H R := disjoint_left.mpr fun i hi hi' =>
      (not_lt.mpr (show i ≤ n from hi.2)) hi'.2
    rw [← hq,show P = noneProb G H from rfl,← none_union hg hH hR hd]
    refine none_anti hg (union_subset hH hR) ?_
    intro i hi
    rcases le_or_gt i n with h|h
    · exact Or.inl ⟨hi,h⟩
    · exact Or.inr ⟨hS hi,h⟩
  have hlow' : P*q ≤ noneProb F T := by
    have hd : Disjoint H {0} := disjoint_left.mpr fun i hi hi' =>
      no_zero E ((mem_singleton_iff.mp hi') ▸ hH hi)
    rw [← he,← hq',← none_union hf hH' h0 hd]
    refine none_anti hf (union_subset hH' h0) ?_
    intro i hi
    rcases hi.1 with h|h
    · exact Or.inr h
    · exact Or.inl ⟨⟨h.1,hi.2⟩,h.2⟩
  have hu : noneProb G S ≤ P := none_anti hg hS inter_subset_left
  have hu' : noneProb F T ≤ P := (none_anti hf hT hHT).trans_eq he
  have hd : |noneProb F T - noneProb G S| ≤ P - P*q :=
    abs_sub_le_iff.mpr ⟨sub_le_sub hu' hlow,sub_le_sub hu hlow'⟩
  let a := exp (-s * G.ν.real univ)
  have ha : a ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1) measureReal_nonneg)
  have hq1 : q ≤ 1 := hq ▸ (none_mem hg hR).2
  rw [probLeft,fail,fail,show ((base E n).addStream E.ordinary.ν).ν = E.ordinary.ν
    from zero_add _]
  change |a * noneProb F T - a * noneProb G S| ≤ 1-q
  rw [← mul_sub,abs_mul,abs_of_pos (show 0 < a from exp_pos _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) ha).trans (hd.trans ?_)
  rw [← mul_one_sub]
  exact mul_le_of_le_one_left (sub_nonneg.mpr hq1) (none_mem hg hH).2

end Sharp.Prices.Approx
