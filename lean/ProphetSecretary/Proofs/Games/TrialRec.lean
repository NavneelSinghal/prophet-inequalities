module

public import ProphetSecretary.Proofs.Games.TrialObs
public import ProphetSecretary.Proofs.Games.TrialOperator
public import ProphetSecretary.Proofs.Games.TrialPath
public import ProphetSecretary.Proofs.Games.TrialSplit
public import ProphetSecretary.Proofs.Games.TrialEarly
public import ProphetSecretary.Proofs.Games.FlowEquation

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow Next
variable {G : Game} {B K s : ℝ} {S : State} {p f : Field}

theorem late_empty (p f : Field) (S : State) (s : ℝ) :
    late p f S s ∅ = 0 := by simp [late]

theorem test_split (G : Game) (S : State) (hs : s ∈ Ioc (0:ℝ) 1)
    (hp : ∀ S, Measurable (p S)) (hf : ∀ S, Measurable (f S))
    (hk : ∀ S, ∀ t ∈ Icc (0:ℝ) 1, |f S t| ≤ K) (w : Draw) :
    test p f S s (offers G w) =
      (∫ t, if ∀ a ∈ offers G w, t ≤ a.1 then f S (s*(1-t)) else 0 ∂uniform)
        + late p f S s (offers G w) := by
  rw [← events_encode]
  let E := G.events (encode w)
  have he : MeasurableSet {t | ∃ e ∈ E, e.1 < t} :=
    past_meas G (w:=fun _ : ℝ => encode w) measurable_const measurable_id
  have hh : MeasurableSet {t | ∀ e ∈ E, t ≤ e.1} := by
    simpa only [Set.compl_ofPred,not_exists,not_and,not_lt] using he.compl
  have hK : 0 ≤ K := (abs_nonneg _).trans (hk S 0 ⟨le_rfl,zero_le_one⟩)
  have h₁ : Integrable (fun t => if ∀ a ∈ E, t ≤ a.1 then f S (s*(1-t)) else 0) uniform := by
    refine Integrable.of_bound (Measurable.ite hh ((hf S).comp
      (measurable_const.mul (measurable_const.sub measurable_id)))
      measurable_const).aestronglyMeasurable K ?_
    filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    split
    · exact hk S _ (rem_mem hs ht)
    · simpa only [abs_zero] using hK
  have h₂ : Integrable (fun t => if ∃ a ∈ E, a.1 < t then reward p f S s E t else 0)
      uniform := by
    refine Integrable.of_bound (Measurable.ite he (reward_meas G S s hp hf
      (w:=fun _ : ℝ => encode w) measurable_const measurable_id)
      measurable_const).aestronglyMeasurable K ?_
    filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    split
    · exact reward_bound p S hs hk E ht
    · simpa only [abs_zero] using hK
  unfold test late
  rw [← integral_add h₁ h₂]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  by_cases h : ∃ a ∈ E, a.1 < t
  · have hn : ¬∀ a ∈ E, t ≤ a.1 := by simpa using h
    simp only [h,hn,ite_true,ite_false,zero_add]
    rfl
  · have hy : ∀ a ∈ E, t ≤ a.1 := by simpa using h
    have hr : alive p S s E t := fun e he ht => ((hy e he).not_gt ht).elim
    have ha : seen S E t = S :=
      Finset.filter_true_of_mem fun _ _ e he ht => ((hy e he).not_gt ht).elim
    change reward p f S s E t = _
    simp only [reward,hr,ha,h,ite_true,ite_false,add_zero]
    exact (ite_eq_left hy).symm


theorem part_eq_jump (h : regular G B) (hS : (S : Set ℕ) ⊆ G.active) (hs : s ∈ Ioc 0 1)
    (p f : Field) (j : ℕ) {z : ℝ × ℝ} (hz : z.1 ∈ Ioo (0:ℝ) 1) :
    s * realPart (G.subset S s) (late p f S s) j z =
      jump G p (value G p f) (drop S j) s z := by
  let F := G.subset S s
  let T := drop S j
  let e := point j z
  have ht : e.1 ∈ Ioo (0:ℝ) 1 := hz
  have hr : regular F B := regular_subset h S hs
  have ha : (F.without j).active = (T : Set ℕ) := by
    ext i
    simp [Game.without,show F.active = _ from active_subset hS s,T,drop]
  have hT : (T : Set ℕ) ⊆ G.active := fun _ hi => hS (Finset.mem_filter.mp hi).1
  have hu : rest F e = G.subset T (s*(1-z.1)) := by
    change (F.without j).subset univ (1-z.1) = _
    simp only [Game.subset,inter_univ,ha,inter_eq_right.mpr hT,ENNReal.ofReal_mul hs.1.le]
    simp only [F,Game.without,Game.subset,smul_smul]
    rw [mul_comm (ENNReal.ofReal (1-z.1)),← mul_assoc,mul_comm (1-z.1)]
  have he : F.ν.real univ = s*G.ν.real univ := by
    simp [F,Game.subset,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.1.le]
  have hrest := bounded_rest hr.1 ht
  have hν := rate_rest hr.2.2.2.1 e
  have hc : realMean (rest F e) (fun E => late p f S s (insert e (advance e.1 '' E))) =
      (1-z.1) * (if z.2 ≤ p T (s*(1-z.1)) then expTest G p f T (s*(1-z.1)) else 0) := by
    unfold realMean
    by_cases hdec : z.2 ≤ p T (s*(1-z.1))
    · rw [ite_eq_left hdec,expTest,← hu,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [draw_ae hrest hν] with w hw
      rw [late_insert ht (fun a ha => (hw a ha).1)]
      simp only [e,point,amount,source,show drop S j = T from rfl,ite_eq_left hdec]
    · rw [ite_eq_right hdec,mul_zero]
      refine Eq.trans (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_) (by simp)
      filter_upwards [draw_ae hrest hν] with w hw
      rw [late_insert ht (fun a ha => (hw a ha).1)]
      simp only [e,point,amount,source,show drop S j = T from rfl,ite_eq_right hdec,mul_zero]
  unfold Next.realPart
  change s * ((1-z.1)^(F.without j).active.ncard * exp (-(F.ν.real univ)*z.1) *
    realMean (rest F e) (fun E => late p f S s (insert e (advance e.1 '' E)))) =
    jump G p (value G p f) T s z
  rw [hc,ha,he,Set.ncard_coe_finset,jump,density]
  unfold value
  split_ifs <;> ring


theorem step_eq (h : regular G B) (hS : (S : Set ℕ) ⊆ G.active) (hs : s ∈ Ioc 0 1)
    (hp : ∀ S, Measurable (p S)) (hf : ∀ S, Measurable (f S))
    (hk : ∀ S, ∀ t ∈ Icc (0:ℝ) 1, |f S t| ≤ K) :
    Good G p (value G p f) S s ∧ |value G p f S s| ≤ K ∧
    value G p f S s = step G p f (value G p f) S s := by
  let F := G.subset S s
  have hr : regular F B := regular_subset h S hs
  have hA : F.active = (S:Set ℕ) := active_subset hS s
  have ha : F.active.Finite := hA.symm ▸ S.finite_toSet
  have hl : ha.toFinset = S := by ext; simp [hA]
  have hv := hr.2.2.2.1
  have := law_prob hr.1 hv
  have hm := obs_late F S s hp hf
  have hb := late_bound p S hs hk
  let g := late p f S s
  have hi (j : ℕ) (hj : j ∈ F.indices) :
      Integrable (jump G p (value G p f) (drop S j) s) (uniform.prod (F.marks j)) ∧
      s * (∫ z, Next.realPart F g j z ∂uniform.prod (F.marks j)) =
        ∫ z, jump G p (value G p f) (drop S j) s z ∂uniform.prod (F.marks j) := by
    have hu : IsFiniteMeasure (F.marks j) := by
      cases j with
      | zero => exact ⟨hv⟩
      | succ i =>
        have hi : i ∈ F.active := by simpa [Game.indices] using hj
        have := (hr.1.2.2.1 i hi).1.1
        exact inferInstanceAs (IsFiniteMeasure (F.law i))
    have ht : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
      rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    have he : (fun z => s * Next.realPart F g j z) =ᵐ[uniform.prod (F.marks j)]
        jump G p (value G p f) (drop S j) s :=
      (Measure.quasiMeasurePreserving_fst.ae ht).mono fun _ hz => part_eq_jump h hS hs p f j hz
    rw [← integral_const_mul]
    exact ⟨((integrable_realPart hr.1 ha hv hm hb hj).const_mul s).congr he,
      integral_congr_ae he⟩
  have h0 := hi 0 (mem_insert _ _)
  rw [drop_zero] at h0
  have h₁ (i : ℕ) (hi' : i ∈ S) :=
    hi (i+1) (Or.inr ⟨i,hA.symm ▸ (show i ∈ (S:Set ℕ) from hi'),rfl⟩)
  simp_rw [drop_succ] at h₁
  refine ⟨⟨h0.1,fun i hi => (h₁ i hi).1⟩,?_,?_⟩
  · rw [value,abs_mul,abs_of_pos hs.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ?_
    unfold expTest
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (μ:=Next.law F) (C:=K) ?_).trans (by simp)
    exact .of_forall fun w => (Real.norm_eq_abs _).le.trans (test_bound p S hs hk _)
  · have hx : Integrable (fun w => g (offers F w)) (Next.law F) :=
      Integrable.of_bound hm.aestronglyMeasurable K (.of_forall fun _ =>
        (Real.norm_eq_abs _).le.trans (hb _))
    have hy : Integrable (fun w => test p f S s (offers F w)) (Next.law F) :=
      Integrable.of_bound (obs_test F S s hp hf).aestronglyMeasurable K (.of_forall fun _ =>
        (Real.norm_eq_abs _).le.trans (test_bound p S hs hk _))
    have hh := early_mean hr ha (g:=fun t => f S (s*(1-t)))
      ((hf S).comp (measurable_const.mul (measurable_const.sub measurable_id)))
      (fun t ht => hk S _ (rem_mem hs ht))
    have hd := split_real hr.1 ha hv hm (late_empty p f S s) hb
    rw [hl] at hd
    have hν : F.ν.real univ = s*G.ν.real univ := by
      simp [F,Game.subset,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.1.le]
    rw [hA,Set.ncard_coe_finset,hν] at hh
    have he : expTest G p f S s - realMean F g =
        ∫ t, density G S s t * f S (s*(1-t)) ∂uniform := by
      refine Eq.trans ?_ hh
      unfold expTest realMean
      rw [← integral_sub hy hx]
      exact integral_congr_ae (.of_forall fun w => sub_eq_of_eq_add (test_split F S hs hp hf hk w))
    rw [value,eq_add_of_sub_eq he,hd,mul_add,mul_add,Finset.mul_sum,← add_assoc,step]
    exact congrArg₂ (· + ·) (congrArg (sourceTerm G f S s + ·) h0.2)
      (Finset.sum_congr rfl fun i hi => (h₁ i hi).2)

end Sharp.PS.Trial
