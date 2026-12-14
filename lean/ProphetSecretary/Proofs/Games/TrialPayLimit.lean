module

public import ProphetSecretary.Proofs.Games.TrialField
public import ProphetSecretary.Proofs.Games.TrialStable

/-! Continuity of the trial payment and approximation by finite games. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.Trial
open Flow Game

variable {G R F : Game} {B BR BF K : ℝ} {g : ℝ → ℝ} {gn : ℕ → ℝ → ℝ}

private def trialReward (R F : Game) (j : ℕ) (g : ℝ → ℝ) (z : Sample × ℝ) :=
  if R.H j z.2 z.1 then g (F.W j (max 0 (min 1 z.2)) z.1) else 0

private theorem trialReward_meas (j : ℕ) (hr : R.bounded BR) (hrb : R.bonus = 0)
    (hf : F.bounded BF) (hfb : F.bonus = 0) (hg : Continuous g) :
    Measurable (trialReward R F j g) :=
  Measurable.ite (measurableSet_setOfPred.mpr (measurable_H hr hrb j))
    (hg.measurable.comp (measurable_W hf hfb j)) measurable_const

private theorem pay_eq (G R F : Game) (j : ℕ) (g : ℝ → ℝ) :
    pay G R F j g = ∫ w, ∫ t, trialReward R F j g (w,t) ∂uniform ∂G.sample := by
  refine integral_congr_ae (.of_forall fun w => integral_congr_ae ?_)
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [ht] with t ht
  simp only [trialReward,W_clamp F j w (Ioc_subset_Icc_self ht)]

private theorem pay_tendsto {A D E : ℕ → Game} {U V : ℕ → ℝ} {W : ℕ → Sample → Sample}
    (h : G.bounded B) (j : ℕ) (hw : ∀ n, MeasurePreserving (W n) G.sample (A n).sample)
    (hd : ∀ n, (D n).bounded (U n)) (hdb : ∀ n, (D n).bonus = 0)
    (he : ∀ n, (E n).bounded (V n)) (heb : ∀ n, (E n).bonus = 0)
    (hgn : ∀ n, Continuous (gn n)) (hgK : ∀ n, ∀ x ≥ 0, |gn n x| ≤ K)
    (hs : ∀ᵐ w ∂G.sample, ∀ t ∈ Ioo (0:ℝ) 1,
      ∀ᶠ n in atTop, ((D n).H j t (W n w) ↔ R.H j t w))
    (hv : ∀ (w : Sample) (t : ℝ), t ∈ Icc (0:ℝ) 1 →
      Tendsto (fun n => gn n ((E n).W j t (W n w))) atTop (𝓝 (g (F.W j t w)))) :
    Tendsto (fun n => pay (A n) (D n) (E n) j (gn n)) atTop (𝓝 (pay G R F j g)) := by
  have := sample_prob h
  have hm (n : ℕ) := trialReward_meas j (hd n) (hdb n) (he n) (heb n) (hgn n)
  have heq (n : ℕ) : pay (A n) (D n) (E n) j (gn n) =
      ∫ w, ∫ t, trialReward (D n) (E n) j (gn n) (W n w,t) ∂uniform ∂G.sample := by
    rw [pay_eq,← (hw n).map_eq]
    exact integral_map (hw n).measurable.aemeasurable
      (hm n).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hb (n : ℕ) (w : Sample) (t : ℝ) :
      ‖trialReward (D n) (E n) j (gn n) (W n w,t)‖ ≤ K := by
    rw [trialReward,Real.norm_eq_abs]
    split
    · exact hgK n _ (W_nonneg (he n) (heb n) j _
        ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hgK n 0 le_rfl)
  simp_rw [heq]
  rw [pay_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ => K)
    (fun n => ((hm n).stronglyMeasurable.integral_prod_right'.comp_measurable
      (hw n).measurable).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    refine .of_forall fun w => ?_
    simpa using norm_integral_le_of_norm_le_const
      (μ := uniform) (.of_forall (hb n w))
  filter_upwards [hs] with w hs
  refine tendsto_integral_of_dominated_convergence (fun _ => K)
    (fun n => ((hm n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall (hb n w)) ?_
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [ht,uniform.ae_ne 1] with t ht hne
  have ha := hs t ⟨ht.1,ht.2.lt_of_ne hne⟩
  simp only [trialReward,min_eq_right ht.2,max_eq_right ht.1.le]
  by_cases hh : R.H j t w
  · rw [ite_eq_left hh]
    refine (hv w t (Ioc_subset_Icc_self ht)).congr' ?_
    filter_upwards [ha] with n hn
    rw [ite_eq_left (hn.mpr hh)]
  · rw [ite_eq_right hh]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha] with n hn
    rw [ite_eq_right (mt hn.mp hh)]

theorem pay_limit {R F : ℕ → Game} {BR BF : ℕ → ℝ}
    (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J) (j : ℕ)
    (hr : ∀ n, (R n).bounded (BR n)) (hrb : ∀ n, (R n).bonus = 0)
    (hrj : ∀ n, (R n).J = G.J) (hra : ∀ n, (R n).active = G.active)
    (hrv : ∀ S ⊆ G.active, ∀ s ∈ Icc (0:ℝ) 1,
      Tendsto (fun n => (R n).v S s) atTop (𝓝 (G.v S s)))
    (hf : ∀ n, (F n).bounded (BF n)) (hfb : ∀ n, (F n).bonus = 0)
    (hfa : ∀ n, (F n).active = G.active)
    (hfv : ∀ S ⊆ G.active, ∀ s ∈ Icc (0:ℝ) 1,
      Tendsto (fun n => (F n).v S s) atTop (𝓝 (G.v S s)))
    (hg : Continuous g) (hgK : ∀ x ≥ 0, |g x| ≤ K) :
    Tendsto (fun n => pay G (R n) (F n) j g) atTop (𝓝 (pay G G G j g)) := by
  refine pay_tendsto (A := fun _ => G) (W := fun _ => id) (gn := fun _ => g)
    h j (fun _ => MeasurePreserving.id _) hr hrb hf hfb (fun _ => hg) (fun _ => hgK)
    (H_stable h hb hJ j hr hrb hrj hra hrv) ?_
  intro w t ht
  apply (hg.tendsto _).comp
  have hu := hfv ((G.without j).pending w t) (fun _ hi => hi.1.1) (1-t)
    ⟨sub_nonneg.mpr ht.2,sub_le_self 1 ht.1⟩
  simpa only [W,Game.pending,without,hfa,id_eq] using hu

private theorem cut_W (hf : F.bounded BF) (hfb : F.bonus = 0)
    (j : ℕ) (w : Sample) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Tendsto (fun n => (Cut.cut F n).W j t (Cut.out n w)) atTop (𝓝 (F.W j t w)) := by
  let S := (F.without j).pending w t
  have he (n : ℕ) : (Cut.cut F n).W j t (Cut.out n w) = (Cut.cut F n).v S (1-t) := by
    have hs : (Cut.cut F n).active ∩ ((Cut.cut F n).without j).pending (Cut.out n w) t =
        (Cut.cut F n).active ∩ S := by
      ext i
      simp only [S,Game.pending,without,Cut.cut,Cut.out,mem_inter_iff,mem_ofPred_eq,
        Prod.map_fst,id_eq]
      tauto
    simp only [W,v,Game.subset,hs]
  simp_rw [he]
  exact (Cut.uniform_v hf hfb S).tendsto_at ⟨sub_nonneg.mpr ht.2,sub_le_self 1 ht.1⟩

theorem pay_cut (h : G.bounded B) (j : ℕ)
    (hr : R.bounded BR) (hrb : R.bonus = 0) (hrj : 0 < R.J) (hra : R.active = G.active)
    (hf : F.bounded BF) (hfb : F.bonus = 0) (_hg : Continuous g)
    (hgn : ∀ n, Continuous (gn n)) (hgK : ∀ n, ∀ x ≥ 0, |gn n x| ≤ K)
    (hlim : ∀ x ≥ 0, ∀ x' : ℕ → ℝ, (∀ n, 0 ≤ x' n) → Tendsto x' atTop (𝓝 x) →
      Tendsto (fun n => gn n (x' n)) atTop (𝓝 (g x))) :
    Tendsto (fun n => pay (Cut.cut G n) (Cut.cut R n) (Cut.cut F n) j (gn n))
      atTop (𝓝 (pay G R F j g)) := by
  refine pay_tendsto (A := Cut.cut G) (D := Cut.cut R) (E := Cut.cut F)
    (U := fun _ => BR) (V := fun _ => BF) h j (Cut.out_map h)
    (Cut.bounded hr) (fun _ => hrb) (Cut.bounded hf) (fun _ => hfb) hgn hgK ?_ ?_
  · exact H_stable_cut_cross (F := fun _ => R) (K := fun _ => BR)
      h hra hr hrb hrj j (fun _ => hr) (fun _ => hrb) (fun _ => rfl) (fun _ => rfl)
        (fun S _ _ hs => (Cut.uniform_v hr hrb S).tendsto_at hs)
  · intro w t ht
    exact hlim _ (W_nonneg hf hfb j w ht) _
      (fun n => W_nonneg (Cut.bounded hf n) hfb j _ ht) (cut_W hf hfb j w ht)

end Sharp.PS.Trial
