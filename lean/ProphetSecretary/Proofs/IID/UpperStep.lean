module

public import ProphetSecretary.Proofs.IID.UpperODE

/-! Compare the limiting equations to upper solutions on a step
parameterized by the unit interval. The upper solutions may start
strictly above the true values. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
namespace Sharp.IID.Upper
open Ranked.BellmanODE

private theorem step_compare {f g f' g' : ℝ → ℝ}
    (h0 : f 0 ≤ g 0) (hf : ∀ s ∈ T, HasDerivWithinAt f (f' s) T s)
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
    ⟨⟨0,left_mem_Icc.mpr ht.1⟩,show f 0 - g 0 ≤ 0 from sub_nonpos.mpr h0⟩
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

theorem upper_step {I : Ranked} {v w V W : ℝ → ℝ} {a h : ℝ} (hl : limiting I v w)
    (ha : 0 ≤ a) (hh : 0 ≤ h) (hb : a+h ≤ 1) (hv : v a ≤ V 0) (hw : w a ≤ W 0)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ∃ dV dW : ℝ, HasDerivAt V dV t ∧ HasDerivAt W dW t ∧
      h*(gain I 1 (V t)+1) ≤ dV ∧ h*(gain I (a+h*t) (W t)+(a+h*t+max I.d (V t))) ≤ dW) :
    v (a+h) ≤ V 1 ∧ w (a+h) ≤ W 1 := by
  let τ (t : ℝ) := a+h*t
  have hm : MapsTo τ T T := fun _ ht =>
    ⟨add_nonneg ha (mul_nonneg hh ht.1),
      (add_le_add le_rfl (mul_le_of_le_one_right hh ht.2)).trans hb⟩
  have hdτ (t : ℝ) : HasDerivWithinAt τ h T t := by
    simpa only [τ,mul_one] using (((hasDerivAt_id' t).const_mul h).const_add a).hasDerivWithinAt
      (s := T)
  have he (t : ℝ) (ht : t ∈ T) :
      HasDerivAt V (deriv V t) t ∧ HasDerivAt W (deriv W t) t ∧
      h*(gain I 1 (V t)+1) ≤ deriv V t ∧
      h*(gain I (τ t) (W t)+(τ t+max I.d (V t))) ≤ deriv W t := by
    obtain ⟨dV,dW,hV,hW,hu⟩ := hs t ht
    rw [hV.deriv,hW.deriv]
    exact ⟨hV,hW,hu⟩
  have hV : ∀ t ∈ T, (v ∘ τ) t ≤ V t := by
    refine step_compare (f' := fun t => (gain I 1 (v (τ t))+1)*h) (g' := deriv V)
      (by simpa only [Function.comp_apply,τ,mul_zero,add_zero] using hv)
      (fun t ht => ((hl.2.2 _ (hm ht)).1.comp t (hdτ t) hm))
      (fun t ht => (he t ht).1.hasDerivWithinAt) ?_
    intro t ht hv'
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (add_le_add (gain_mono I 1 hv') le_rfl) hh).trans
      (he t ht).2.2.1
  have hW : ∀ t ∈ T, (w ∘ τ) t ≤ W t := by
    refine step_compare
      (f' := fun t => (gain I (τ t) (w (τ t))+(τ t+max I.d (v (τ t))))*h)
      (g' := deriv W) (by simpa only [Function.comp_apply,τ,mul_zero,add_zero] using hw)
      (fun t ht => ((hl.2.2 _ (hm ht)).2.comp t (hdτ t) hm))
      (fun t ht => (he t ht).2.1.hasDerivWithinAt) ?_
    intro t ht hw'
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (add_le_add (gain_mono I (τ t) hw')
      (add_le_add le_rfl (max_le_max le_rfl (hV t ht)))) hh).trans (he t ht).2.2.2
  have ht : (1:ℝ) ∈ T := right_mem_Icc.mpr zero_le_one
  simpa only [Function.comp_apply,τ,mul_one] using And.intro (hV 1 ht) (hW 1 ht)

end Sharp.IID.Upper
