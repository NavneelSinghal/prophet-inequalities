module

public import ProphetSecretary.Proofs.Games.SmallPendingCount
public import ProphetSecretary.Proofs.Games.FirstWait
public import ProphetSecretary.Proofs.Games.RaiseTrial
public import ProphetSecretary.Proofs.Games.RaiseLowerTime
public import ProphetSecretary.Proofs.Games.RaiseSum
public import ProphetSecretary.Proofs.Games.RaiseLaws
public import ProphetSecretary.Proofs.Games.TrialContactLaw
public import ProphetSecretary.Proofs.Games.CalPrior

/-! Positivity of the gain integrated against the erased mass,
lift.tex lines 278–290. The expected sum of the pending offers is
proportional to the remaining time, so a positive trial mark has
positive expected gain for a nonempty interval of times. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Percentile
open Game

variable {E : Normal} {G : Game} {i j : ℕ} {x y s : ℝ}

private theorem means (h : E.valid) : Small.Means E.G := by
  have hu : E.G.finiteUnit := ⟨h.1.1,h.2.1,h.2.2.1⟩
  have hb := h.2.2.2.1
  have : IsFiniteMeasure E.G.ν := ⟨(First.stream_pos hu).1⟩
  constructor
  · have hs := (First.p_sum (E := E) hu (S := E.G.active) le_rfl).mul_right E.G.V
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg_of_ae
      (hb.2.2.1 k k.property).1.2.1) (fun k => ?_) hs
    obtain ⟨ho,hb'⟩ := hb.2.2.1 k k.property
    have := ho.1
    have he : (∫ z, z ∂E.G.law k) ≤
        ∫ z, (Ioi (0:ℝ)).indicator (fun _ => E.G.V) z ∂E.G.law k := by
      refine integral_mono_ae ho.2.2 ((integrable_const _).indicator measurableSet_Ioi) ?_
      filter_upwards [hb'] with z hz
      by_cases hp : 0 < z
      · rw [indicator_of_mem hp]
        exact hz
      · rw [indicator_of_notMem hp]
        exact le_of_not_gt hp
    rw [integral_indicator_const _ measurableSet_Ioi,smul_eq_mul] at he
    exact he
  · refine Integrable.of_bound measurable_id.aestronglyMeasurable E.G.V ?_
    filter_upwards [hb.2.2.2.1] with z hz
    exact (Real.norm_of_nonneg hz.1).trans_le hz.2

private theorem gain_lower (h : Raise.Setup G i y) (hm : Small.Means G)
    (j : ℕ) (hx : 0 < x) (hs : s ∈ Icc (0:ℝ) 1) :
    pos (x-s*G.K₀-s*(∑' k : G.active, ∫ z, z ∂G.law k)) ≤ G.jointGain i j x s := by
  have := sample_prob h.bound
  let a := fun k : G.active => ∫ z, z ∂G.law k
  have ha (k : G.active) : 0 ≤ a k :=
    integral_nonneg_of_ae (h.bound.2.2.1 k k.property).1.2.1
  obtain ⟨hi,he⟩ := Small.total_mean h.bound hs ha hm.1
  let F := G.without (i+1)
  have ht : 1-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  have hf : F.bounded G.V := bounded_without h.bound _
  have hb : F.bonus = 0 := h.unit.1.2.1
  have hm' : Measurable (fun w => pos (x-F.W j (1-s) w)) :=
    (measurable_const.sub (Restore.W_meas_at hf hb j ht)).max measurable_const
  have hi' : Integrable (fun w => pos (x-F.W j (1-s) w)) G.sample := by
    refine Integrable.of_bound hm'.aestronglyMeasurable x (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ pos _ from le_max_right _ _)]
    exact max_le (sub_le_self _ (W_nonneg hf hb j w ht)) hx.le
  have heq := Raise.joint_eq G i j x (1-s)
  rw [sub_sub_cancel] at heq
  rw [heq]
  refine max_le ?_ (integral_nonneg fun _ => le_max_right _ _)
  have he' : (∫ w, x-s*G.K₀-Small.total G s a w ∂G.sample) = x-s*G.K₀-s*∑' k, a k := by
    rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,he]
  refine le_trans he'.ge (integral_mono ((integrable_const _).sub hi) hi' fun w => ?_)
  let S := (F.without j).pending w (1-s)
  have hu := Small.upper h.unit.1 hm.1 hm.2 S hs
  have hv : F.W j (1-s) w ≤ s*G.K₀ + Small.total G s a w := by
    rw [show F.W j (1-s) w = G.v S s by
      rw [show F = G.without (i+1) from rfl,Raise.joint_price_eq,sub_sub_cancel]]
    refine hu.trans (add_le_add le_rfl ?_)
    have ht' : Summable (fun k : G.active => if k.val ∈ S then a k else 0) :=
      hm.1.indicator {k : G.active | k.val ∈ S}
    refine ht'.tsum_le_tsum (fun k => ?_) (Small.total_sum hm.1 s w)
    split
    next hk => rw [indicator_of_mem (show w ∈ Small.left s k from hk.2)]
    next => exact indicator_nonneg (fun _ _ => ha k) _
  exact (sub_add_eq_sub_sub x _ _).ge.trans
    ((sub_le_sub_left hv x).trans (le_max_left _ _))

theorem integrated_pos (h : E.valid) (hr : Raise.Setup E.G i y) (j : ℕ)
    (hx : 0 < x) : 0 < E.G.integratedGain i j x := by
  let f (s : ℝ) := pos (x-s*E.G.K₀-s*(∑' k : E.G.active, ∫ z, z ∂E.G.law k))
  have hc : Continuous f := by unfold f pos; fun_prop
  have hp : 0 < ∫ s in (0:ℝ)..1, f s :=
    intervalIntegral.integral_pos zero_lt_one hc.continuousOn (fun _ _ => le_max_right _ _)
      ⟨0,left_mem_Icc.mpr zero_le_one,by simp [f,pos,hx]⟩
  exact hp.trans_le (intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
    (Raise.joint_time_int hr j x) (fun _ hs => gain_lower hr (means h) j hx hs))

/-- If the principal label is raised there is an ordinary support
point below y. Otherwise the atom at d itself contributes. -/
theorem erased_pos (h : E.valid) (hi : i ∈ E.G.active) (hy : 0 < y)
    (hs : supports (E.G.law i) y) (hne : i = 0 → E.a < y) :
    ∃ j ∈ E.G.indices, 0 < E.G.erased i y j univ := by
  have ⟨_,_,_,_,_,_,_,h0,_,_,_,hd,ha,hp,he,_⟩ := h
  by_cases heq : i = 0
  · subst i
    let A := {x : ℝ | 0 < x ∧ ∃ j ∈ E.ordinary.indices, supports (E.G.marks j) x}
    have hA : A.Nonempty := by
      by_contra ht
      change E.a = sInf A at he
      rw [not_nonempty_iff_eq_empty.mp ht,Real.sInf_empty] at he
      exact (hd.trans ha).ne' he
    obtain ⟨x,⟨hx,j,hj,hsp⟩,hxy⟩ := exists_lt_of_csInf_lt hA (he.symm.trans_lt (hne rfl))
    have hj' := Contact.index hj
    refine ⟨j,hj'.1,?_⟩
    rw [erased,ite_eq_right hj'.2.symm,Measure.restrict_apply_univ]
    exact (Measure.mem_support_iff_forall _).mp (Cal.support_iff.mp hsp) _ (Ioo_mem_nhds hx hxy)
  · have hh : i ∈ E.ordinary.active := ⟨hi,Nat.succ_ne_succ_iff.mpr heq⟩
    have hu := Contact.lower (E := E) h (j := i+1) (.inr ⟨i,hh,rfl⟩) hy hs
    have hp' : 0 < E.G.law 0 {E.d} := (ENNReal.toReal_pos_iff.mp hp).1
    refine ⟨1,.inr ⟨0,h0,rfl⟩,?_⟩
    rw [erased,ite_eq_right (Nat.succ_ne_succ_iff.mpr (Ne.symm heq)),Measure.restrict_apply_univ]
    exact hp'.trans_le (measure_mono (singleton_subset_iff.mpr ⟨hd,ha.trans_le hu⟩))

theorem positive (h : E.valid) (hi : i ∈ E.G.active) (hy : 0 < y)
    (hs : supports (E.G.law i) y) (hne : i = 0 → E.a < y) (hr : Raise.Setup E.G i y) :
    0 < E.G.trialSum (E.G.erased i y) (E.G.integratedGain i) := by
  obtain ⟨j,hj,hp⟩ := erased_pos h hi hy hs hne
  have hl := (Raise.laws hr).1
  have hg (k : ℕ) : ∀ᵐ x ∂E.G.erased i y k, 0 < E.G.integratedGain i k x :=
    (Raise.erased_mem E.G i k y).mono fun _ hx => integrated_pos h hr k hx.1
  refine (Raise.summable_gain hr hl).tsum_pos
    (fun k => integral_nonneg_of_ae ((hg k).mono fun _ hx => hx.le)) ⟨j,hj⟩ ?_
  refine (integral_pos_iff_support_of_nonneg_ae ((hg j).mono fun _ hx => hx.le)
    (Raise.gain_int hr hl hj)).mpr ?_
  exact hp.trans_le (measure_mono_ae ((hg j).mono fun _ hx _ => hx.ne'))

end Sharp.PS.Percentile
