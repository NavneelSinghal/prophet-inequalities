module

public import ProphetSecretary.Proofs.IID.AdmissionData

/-! The two inverse admission schedules for the middle interval.
The second schedule is inverted only on its strictly increasing part,
so at time zero every rank up through the splice has been admitted. -/

@[expose] public section
noncomputable section
open Set
namespace Sharp.IID.Middle

private theorem inverse_cut {a l : ℝ} {F : ℝ → ℝ} (ha : a ≤ l)
    (hc : ContinuousOn F (Icc a l)) (hm : StrictMonoOn F (Icc a l))
    (h0 : F a = 0) (h1 : F l ≤ 1) :
    ∃ b : ℝ → ℝ, Continuous b ∧ (∀ t, b t ∈ Icc a l) ∧
      (∀ v ∈ Icc a l, F v ∈ Icc 0 1) ∧
      (∀ v ∈ Icc a l, b (F v) = v) ∧
      (∀ t ≥ 0, ∀ v ∈ Icc a l, (v ≤ b t ↔ F v ≤ t)) ∧
      (∀ t ≥ F l, b t = l) := by
  have hF (v) (hv : v ∈ Icc a l) : F v ∈ Icc 0 (F l) :=
    ⟨h0.ge.trans (hm.monotoneOn (left_mem_Icc.mpr ha) hv hv.1),
      hm.monotoneOn hv (right_mem_Icc.mpr ha) hv.2⟩
  have hl := (hF l (right_mem_Icc.mpr ha)).1
  let f : Icc a l → Icc 0 (F l) := fun v => ⟨F v,hF _ v.2⟩
  have hf : StrictMono f := fun u v huv => hm u.2 v.2 huv
  have hs : Function.Surjective f := by
    intro t
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc ha hc
      (show t.val ∈ Icc (F a) (F l) by rw [h0]; exact t.2)
    exact ⟨⟨v,hv⟩,Subtype.ext he⟩
  let e := StrictMono.orderIsoOfSurjective f hf hs
  let b := fun t => (e.symm (projIcc 0 (F l) hl t)).val
  have hadmit (t) (ht : 0 ≤ t) (v) (hv : v ∈ Icc a l) : v ≤ b t ↔ F v ≤ t := by
    change (⟨v,hv⟩ : Icc a l) ≤ e.symm (projIcc _ _ _ t) ↔ _
    rw [← e.le_iff_le, e.apply_symm_apply]
    rcases le_total t (F l) with ht'|ht'
    · rw [projIcc_of_mem hl ⟨ht,ht'⟩]
      rfl
    · rw [projIcc_of_right_le hl ht']
      exact iff_of_true (hF v hv).2 ((hF v hv).2.trans ht')
  refine ⟨b, continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc),
    fun _ => (e.symm _).2, fun v hv => Icc_subset_Icc_right h1 (hF v hv),
    ?_, hadmit, ?_⟩
  · intro v hv
    unfold b
    rw [projIcc_of_mem hl (hF v hv)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨v,hv⟩)
  · intro t ht
    exact le_antisymm (e.symm (projIcc _ _ hl t)).2.2
      ((hadmit t (hl.trans ht) l (right_mem_Icc.mpr ha)).mpr ht)

theorem cut_exists {c l h : ℝ} {θ S : ℝ → ℝ} (hc : 0 < c) (hcl : c < l)
    (hθ : ContinuousOn θ (Icc 0 l)) (hm : StrictMonoOn θ (Icc 0 l))
    (h0 : θ 0 = 0) (h1 : θ l ≤ 1) (hS : ContinuousOn S (Icc 0 l))
    (hz : ∀ v ∈ Icc 0 c, S v = 0) (hs : StrictMonoOn S (Icc c l))
    (hu : S l ≤ 1) (hh : h ∈ Icc 0 1) :
    ∃ r : Admission.Rule, r.Valid l ∧ r.Times l θ S ∧ Continuous r.b ∧ Continuous r.a ∧
      r.h = h ∧ (∀ v ∈ Icc 0 l, r.b (θ v) = v) ∧ (∀ v ∈ Icc c l, r.a (S v) = v) ∧
      (∀ t ∈ Icc (θ l) 1, r.b t = l) ∧ (∀ t ∈ Icc (S l) 1, r.a t = l) := by
  obtain ⟨b,hb,hbmem,hθmem,hbi,hbefore,hbt⟩ :=
    inverse_cut (hc.trans hcl).le hθ hm h0 h1
  obtain ⟨a,ha,hamem,hSmem,hai,hafter,hat⟩ :=
    inverse_cut hcl.le (hS.mono (Icc_subset_Icc_left hc.le)) hs
      (hz c (right_mem_Icc.mpr hc.le)) hu
  refine ⟨⟨b,a,h⟩, ⟨hh,hb.measurable,ha.measurable,fun t _ => hbmem t,
    fun t _ => Icc_subset_Icc_left hc.le (hamem t)⟩,
    ⟨hθmem, ?_, fun t ht v hv => hbefore t ht.1.le v (Ioo_subset_Icc_self hv), ?_⟩,
    hb,ha,rfl,hbi,hai,fun t ht => hbt t ht.1,fun t ht => hat t ht.1⟩
  · intro v hv
    rcases le_total v c with hvc|hcv
    · rw [hz v ⟨hv.1,hvc⟩]
      exact left_mem_Icc.mpr zero_le_one
    · exact hSmem v ⟨hcv,hv.2⟩
  · intro t ht v hv
    rcases le_total v c with hvc|hcv
    · rw [hz v ⟨hv.1.le,hvc⟩]
      exact iff_of_true (hvc.trans (hamem t).1) ht.1.le
    · exact hafter t ht.1.le v ⟨hcv,hv.2.le⟩

end Sharp.IID.Middle
