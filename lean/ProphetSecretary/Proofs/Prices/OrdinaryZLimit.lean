module

public import ProphetSecretary.Proofs.Prices.ConditionalStretch
public import ProphetSecretary.Proofs.Games.MassData
import all ProphetSecretary.Proofs.Games.TrialPayLimit

/-! Transfer the after-arrival estimate to the countable game. On the
original clock space intersect each truncated acceptance event with the
original event. Their indicators converge even at atoms of the trial price. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.OrdinaryZ
open Game PS

variable {E : Normal} {B : ℝ} {j : ℕ}

private theorem A_eq (G : Game) (j : ℕ) (x : ℝ) :
    G.A j x = Trial.pay G G G j (fun y => pos (x-y)) := by
  unfold Game.A Trial.pay
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (.of_forall fun w => integral_congr_ae (.of_forall fun t => ?_))
  simp [ind,ite_mul]

private theorem A_limit (h : E.valid) (j : ℕ) :
    Tendsto (fun n => (Cut.cut E.G n).A j E.a) atTop (𝓝 (E.G.A j E.a)) := by
  have hb := Area.bound h
  have hc : Continuous (fun x => pos (E.a-x)) := (continuous_const.sub continuous_id).max
    continuous_const
  have hu (x : ℝ) (hx : 0 ≤ x) : |pos (E.a-x)| ≤ |E.a| := by
    rw [abs_of_nonneg (show 0 ≤ pos (E.a-x) from le_max_right _ _)]
    exact max_le ((sub_le_self _ hx).trans (le_abs_self _)) (abs_nonneg _)
  simp_rw [A_eq]
  exact Trial.pay_cut (gn := fun _ x => pos (E.a-x)) hb j hb h.1.1.2.1 h.1.2.1 rfl
    hb h.1.1.2.1 hc (fun _ => hc) (fun _ => hu) (fun x _ _ _ hx => (hc.tendsto x).comp hx)

private def accepts (E : Normal) (j : ℕ) : Set (Sample × ℝ) :=
  {z | E.G.H j z.2 z.1 ∧ E.G.W j (max 0 (min 1 z.2)) z.1 < E.a ∧ (z.1.1 0).1 < z.2}

private theorem accepts_meas (h : E.G.bounded B) (hb : E.G.bonus = 0) (j : ℕ) :
    MeasurableSet (accepts E j) :=
  (measurableSet_setOfPred.mpr (measurable_H h hb j)).inter
    ((measurableSet_lt (measurable_W h hb j) measurable_const).inter
      (measurableSet_lt ((measurable_pi_apply 0).comp measurable_fst.fst).fst measurable_snd))

private theorem after_eq (h : E.G.bounded B) (hb : E.G.bonus = 0) (j : ℕ) :
    Mass.after E j = (E.G.sample.prod uniform).real (accepts E j) := by
  have := sample_prob h
  have hm := accepts_meas h hb j
  rw [← integral_indicator_one hm,
    integral_prod ((accepts E j).indicator 1) ((integrable_const (1:ℝ)).indicator hm),
    Mass.after]
  apply integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp [indicator,accepts,W_clamp E.G j w (Ioc_subset_Icc_self ht),ind]

private def approx (E : Normal) (n : ℕ) := { E with G := Cut.cut E.G n }

private def pre (E : Normal) (j n : ℕ) :=
  Prod.map (Cut.out n) (id : ℝ → ℝ) ⁻¹' accepts (approx E n) j

private theorem pre_meas (h : E.valid) (j n : ℕ) : MeasurableSet (pre E j n) := by
  have := sample_prob (Area.bound h)
  have := sample_prob (Cut.bounded (Area.bound h) n)
  exact (accepts_meas (E := approx E n) (Cut.bounded (Area.bound h) n) h.1.1.2.1 j).preimage
    (((Cut.out_map (Area.bound h) n).prod (MeasurePreserving.id uniform)).measurable)

private theorem pre_real (h : E.valid) (j n : ℕ) :
    (E.G.sample.prod uniform).real (pre E j n) = Mass.after (approx E n) j := by
  have hg : (approx E n).G.bounded E.G.V := Cut.bounded (Area.bound h) n
  have := sample_prob (Area.bound h)
  have := sample_prob (Cut.bounded (Area.bound h) n)
  have hp := (Cut.out_map (Area.bound h) n).prod (MeasurePreserving.id uniform)
  rw [after_eq hg h.1.1.2.1,measureReal_def,measureReal_def]
  exact congrArg ENNReal.toReal (hp.measure_preimage
    (accepts_meas hg h.1.1.2.1 j).nullMeasurableSet)


private theorem inter_limit (h : E.valid) (j : ℕ) :
    Tendsto (fun n => (E.G.sample.prod uniform).real (accepts E j ∩ pre E j n))
      atTop (𝓝 (Mass.after E j)) := by
  have hb := Area.bound h
  have := sample_prob hb
  have hm := accepts_meas hb h.1.1.2.1 j
  have hn (n : ℕ) := hm.inter (pre_meas h j n)
  rw [after_eq hb h.1.1.2.1,← integral_indicator_one hm]
  simp_rw [fun n => (integral_indicator_one (μ := E.G.sample.prod uniform) (hn n)).symm]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (measurable_one.indicator (hn n)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    exact .of_forall fun z => by simp [indicator]; split <;> simp
  have hH := H_stable_cut (F := fun _ => E.G) (K := fun _ => E.G.V) hb h.1.1.2.1
    h.1.2.1 j (fun _ => hb) (fun _ => h.1.1.2.1) (fun _ => rfl) (fun _ => rfl)
    (fun S _ _ hs => (Cut.uniform_v hb h.1.1.2.1 S).tendsto_at hs)
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Ioc,uniform.ae_ne 1] with t ht hn
    exact ⟨ht.1,ht.2.lt_of_ne hn⟩
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hH,
    measurePreserving_snd.quasiMeasurePreserving.ae ht] with z hz ht
  apply tendsto_const_nhds.congr'
  by_cases ha : z ∈ accepts E j
  · have hs : E.G.H j z.2 z.1 ∧ E.G.W j z.2 z.1 < E.a ∧ (z.1.1 0).1 < z.2 := by
      simpa only [accepts,mem_ofPred_eq,W_clamp E.G j _ (Ioo_subset_Icc_self ht)] using ha
    have hw := Trial.cut_W hb h.1.1.2.1 j z.1 (Ioo_subset_Icc_self ht)
    filter_upwards [hz z.2 ht,hw.eventually (gt_mem_nhds hs.2.1)] with n hh hv
    have hp : z ∈ pre E j n := by
      change (Cut.cut E.G n).H j z.2 (Cut.out n z.1) ∧
        (Cut.cut E.G n).W j (max 0 (min 1 z.2)) (Cut.out n z.1) < E.a ∧ (z.1.1 0).1 < z.2
      rw [W_clamp _ _ _ (Ioo_subset_Icc_self ht)]
      exact ⟨hh.mpr hs.1,hv,hs.2.2⟩
    simp [ha,hp]
  exact .of_forall fun _ => by simp [indicator,ha]

theorem after_limit (h : E.valid) (hj : j ∈ E.ordinary.indices)
    (hfinite : ∀ᶠ n in atTop, j ∈ (Cut.cut E.G n).indices →
      (data E).Z * Mass.after { E with G := Cut.cut E.G n } j ≤ (Cut.cut E.G n).A j E.a) :
    (data E).Z * Mass.after E j ≤ E.G.A j E.a := by
  have := sample_prob (Area.bound h)
  refine le_of_tendsto_of_tendsto ((inter_limit h j).const_mul _) (A_limit h j) ?_
  filter_upwards [hfinite,eventually_gt_atTop j] with n hn hjn
  have hj' : j ∈ (Cut.cut E.G n).indices := by
    rcases hj with rfl | ⟨i,hi,rfl⟩
    · exact Or.inl rfl
    exact Or.inr ⟨i,⟨hi.1,Nat.lt_trans (Nat.lt_succ_self _) hjn⟩,rfl⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Conditional.Z_nonneg h)) (hn hj')
  change _ ≤ Mass.after (approx E n) j
  rw [← pre_real h]
  exact measureReal_mono inter_subset_right

end Sharp.Prices.OrdinaryZ
