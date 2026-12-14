module

public import ProphetSecretary.Proofs.IID.BellmanODE

/-! The limiting Bellman pair absorbs one unit of additional arrival
gain. Comparison uses the fact that gains decrease with the current value. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
namespace Sharp.IID.Upper
open Ranked.BellmanODE

def limiting (I : Ranked) (v w : ℝ → ℝ) : Prop :=
  v 0 = 0 ∧ w 0 = 0 ∧ ∀ t ∈ Icc (0:ℝ) 1,
    HasDerivWithinAt v (gain I 1 (v t) + 1) (Icc 0 1) t ∧
    HasDerivWithinAt w (gain I t (w t) + (t + max I.d (v t))) (Icc 0 1) t

theorem limiting_exists (I : Ranked) : ∃ v w, limiting I v w := by
  obtain ⟨v,h0,hv⟩ := solution I (a := fun _ => 1) (c := fun _ => 1)
    continuousOn_const continuousOn_const (fun _ _ => zero_le_one)
  have hc : ContinuousOn v T := fun s hs => (hv s hs).continuousWithinAt
  obtain ⟨w,hw0,hw⟩ := solution I (a := id) (c := fun s => s + max I.d (v s))
    continuousOn_id (continuousOn_id.add (continuousOn_const.sup hc))
    (fun _ hs => add_nonneg hs.1 (I.hd.trans (le_max_left _ _)))
  exact ⟨v,w,h0,hw0,fun t ht => ⟨hv t ht,hw t ht⟩⟩

private theorem compare {f g f' g' : ℝ → ℝ}
    (h0 : f 0 = g 0) (hf : ∀ s ∈ T, HasDerivWithinAt f (f' s) T s)
    (hg : ∀ s ∈ T, HasDerivWithinAt g (g' s) T s)
    (hle : ∀ s ∈ T, g s ≤ f s → f' s ≤ g' s) (t : ℝ) (ht : t ∈ T) :
    f t ≤ g t := by
  let d := fun s => f s - g s
  have hd (s) (hs : s ∈ T) : HasDerivWithinAt d (f' s - g' s) T s :=
    (hf s hs).sub (hg s hs)
  have hc : ContinuousOn d T := fun _ hs => (hd _ hs).continuousWithinAt
  have hsub : Icc (0:ℝ) t ⊆ T := Icc_subset_Icc_right ht.2
  have hclosed : IsClosed {s : Icc (0:ℝ) t | d s ≤ 0} :=
    isClosed_le (continuousOn_iff_continuous_domRestrict.mp (hc.mono hsub)) continuous_const
  obtain ⟨a,ha,hm⟩ := hclosed.isCompact.exists_isMaxOn
    ⟨⟨0,left_mem_Icc.mpr ht.1⟩,show f 0 - g 0 ≤ 0 from sub_nonpos.mpr h0.le⟩
    continuous_subtype_val.continuousOn
  have hs : Icc a.val t ⊆ T := (Icc_subset_Icc_left a.property.1).trans hsub
  have hdecr : AntitoneOn d (Icc a.val t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => f' s - g' s)
      (convex_Icc _ _) (hc.mono hs)
      (fun s hu => (hd s (hs (interior_subset hu))).mono (interior_subset.trans hs)) ?_
    intro s hu
    apply sub_nonpos.mpr
    apply hle s (hs (interior_subset hu))
    rw [interior_Icc] at hu
    by_contra! hlt
    exact hu.1.not_ge (hm (a := ⟨s,⟨a.property.1.trans hu.1.le,hu.2.le⟩⟩)
      (show f s - g s ≤ 0 from sub_nonpos.mpr hlt.le))
  exact sub_nonpos.mp ((hdecr (left_mem_Icc.mpr a.property.2)
    (right_mem_Icc.mpr a.property.2) a.property.2).trans ha)

theorem limiting_comparison {I K : Ranked} {v w : ℝ → ℝ} (hl : limiting I v w)
    (hd : K.d = I.d) (hg : ∀ {s y : ℝ}, 0 ≤ s → 0 ≤ y → gain K s y ≤ gain I s y + s)
    (he : K.equations K.V K.W) : K.W 1 ≤ w 1 := by
  have hv : ∀ t ∈ T, K.V t ≤ v t := by
    refine compare (f' := fun t => gain K 1 (K.V t)) (g' := fun t => gain I 1 (v t) + 1)
      (he.1.trans hl.1.symm) ?_ (fun _ ht => (hl.2.2 _ ht).1) ?_
    · intro t ht
      simpa only [gain,one_mul] using (he.2.2 t ht).1
    intro t ht ht'
    exact (hg zero_le_one (K.nonneg he t ht).1).trans
      (add_le_add (gain_mono I 1 ht') le_rfl)
  refine compare (f' := fun t => gain K t (K.W t) + max K.d (K.V t))
    (g' := fun t => gain I t (w t) + (t + max I.d (v t)))
    (he.2.1.trans hl.2.1.symm) (fun _ ht => (he.2.2 _ ht).2)
    (fun _ ht => (hl.2.2 _ ht).2) ?_ 1 (right_mem_Icc.mpr zero_le_one)
  intro t ht ht'
  rw [← add_assoc,hd]
  exact add_le_add ((hg ht.1 (K.nonneg he t ht).2).trans
    (add_le_add (gain_mono I t ht') le_rfl)) (max_le_max le_rfl (hv t ht))

end Sharp.IID.Upper
