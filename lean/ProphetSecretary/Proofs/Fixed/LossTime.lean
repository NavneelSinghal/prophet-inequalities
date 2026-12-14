module

public import ProphetSecretary.Proofs.Fixed.LossDraw
public import ProphetSecretary.Proofs.Fixed.LossSchedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Loss


/-! We work on two copies of the unit interval. The event that the
auxiliary path still runs is the condition t ≤ stop z. -/

variable {F : Reduction} {i : ℕ}

theorem uniform_prob : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform]

attribute [local instance] uniform_prob

theorem uniform_mem : ∀ᵐ t ∂uniform, t ∈ Icc (0:ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht

abbrev Pair := ℝ × ℝ
abbrev timeLaw := uniform.prod uniform

theorem clip_time {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (f : Fn) :
    (∫ x in (0:ℝ)..t, f x) = ∫ x, if x ≤ t then f x else 0 ∂uniform := by
  change _ = ∫ x, (Iic t).indicator f x ∂uniform
  rw [intervalIntegral.integral_of_le ht.1,integral_indicator measurableSet_Iic,uniform,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioc_inter_Iic, inf_eq_right.mpr ht.2]

theorem stop_mem (p : Schedule) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    p.stop z ∈ Icc (0:ℝ) 1 := by
  unfold Schedule.stop
  split
  · exact ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem stop_meas (p : Schedule) : Measurable p.stop :=
  Measurable.ite (measurableSet_le measurable_id measurable_const)
    (measurable_const.sub measurable_id) measurable_const

def live (p : Schedule) (a : Pair) : ℝ := ind (a.2 ≤ p.stop a.1)

theorem live_meas (p : Schedule) : Measurable (live p) :=
  ind_meas (measurableSet_le measurable_snd ((stop_meas p).comp measurable_fst))

theorem average_eq {p : Schedule} {f : ℝ → ℝ → ℝ} {g : Pair → ℝ}
    (hi : Integrable g timeLaw)
    (hg : ∀ z t, t ∈ Icc (0:ℝ) 1 → g (z,t) = live p (z,t) * f z t) :
    p.average f = ∫ a, g a ∂timeLaw := by
  rw [Schedule.average, intervalIntegral.integral_of_le zero_le_one, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [uniform_mem] with z hz
  rw [clip_time (stop_mem p hz)]
  apply integral_congr_ae
  filter_upwards [uniform_mem] with t ht
  rw [hg _ _ ht]
  by_cases hh : t ≤ p.stop z <;> simp [live,ind,hh]

def W (F : Reduction) (a : Pair) := if a.2 ∈ Icc (0:ℝ) 1 then F.plan.W a.1 a.2 else 0

theorem W_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (z : ℝ) :
    W F (z,t) = F.plan.W z t := by simp [W,ht]

theorem W_meas (hr : Regular F) : Measurable (W F) := by
  obtain ⟨w,hw,he⟩ := hr
  have hh : W F = fun a : Pair => if a.2 ∈ Icc (0:ℝ) 1 then w a.1 a.2 else 0 := by
    funext a
    unfold W
    split
    · exact (he _ _ ‹_›).1.symm
    · rfl
  rw [hh]
  exact Measurable.ite (measurableSet_Icc.preimage measurable_snd) hw measurable_const

theorem W_nonneg (h : F.base) (hr : Regular F) (a : Pair) :
    0 ≤ F.d + F.G*W F a := by
  unfold W
  split
  · exact (hr.choose_spec.2 _ _ ‹_›).2
  · simpa using (d_pos h).le

def duration (F : Reduction) (a : Pair) (x : ℝ) :=
  ∫ u, if u ≤ a.2 then ind (W F (a.1,u) < x) else 0 ∂uniform

def qual (F : Reduction) (i : ℕ) (a : Pair) :=
  ∫ u, if u ≤ a.2 then F.tail i (F.d + F.G*W F (a.1,u)) else 0 ∂uniform

def survive (F : Reduction) (S : Set ℕ) (a : Pair) := ∏' i : S, (1-qual F i a)

theorem duration_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (z x : ℝ) :
    duration F (z,t) x = F.plan.b z t x := by
  rw [Schedule.b, clip_time ht]
  apply integral_congr_ae
  filter_upwards [uniform_mem] with u hu
  simp only [W_eq hu]

theorem qual_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (z : ℝ) :
    qual F i (z,t) = F.qualifies i z t := by
  rw [Reduction.qualifies, clip_time ht]
  apply integral_congr_ae
  filter_upwards [uniform_mem] with u hu
  simp only [W_eq hu, Reduction.threshold]

theorem survive_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (z : ℝ) (S : Set ℕ) :
    survive F S (z,t) = F.survive S z t := by
  simp only [survive, Reduction.survive, qual_eq ht]

theorem int_meas {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Y} [SFinite μ] {f : X → Y → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => ∫ y, f x y ∂μ) :=
  hf.stronglyMeasurable.integral_prod_right.measurable

theorem duration_meas (hr : Regular F) : Measurable (Function.uncurry (duration F)) := by
  change Measurable (fun x : Pair × ℝ => duration F x.1 x.2)
  unfold duration
  apply int_meas
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst.fst.snd)
    (ind_meas (measurableSet_lt
      ((W_meas hr).comp (measurable_fst.fst.fst.prodMk measurable_snd)) measurable_fst.snd))
    measurable_const

theorem qual_meas (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) :
    Measurable (qual F i) := by
  unfold qual
  apply int_meas
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst.snd)
    ((tail_meas h hi).comp (measurable_const.add (measurable_const.mul
      ((W_meas hr).comp (measurable_fst.fst.prodMk measurable_snd))))) measurable_const

theorem survive_meas (h : F.base) (hr : Regular F) {S : Set ℕ} (hS : S ⊆ F.labels) :
    Measurable (survive F S) :=
  Measurable.tprod fun j : S => measurable_const.sub (qual_meas h hr (hS j.2))

theorem unit_mean {μ : Law} [IsProbabilityMeasure μ] {f : Fn}
    (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) : (∫ x, f x ∂μ) ∈ Icc (0:ℝ) 1 := by
  have h0 := fun x => (hf x).1
  refine ⟨integral_nonneg h0, ?_⟩
  simpa using integral_mono_of_nonneg (μ := μ) (Eventually.of_forall h0) (integrable_const 1)
    (Eventually.of_forall fun x => (hf x).2)

theorem duration_mem (F : Reduction) (a : Pair) (x : ℝ) :
    duration F a x ∈ Icc (0:ℝ) 1 := by
  apply unit_mean
  intro u
  unfold ind
  split_ifs <;> simp

theorem qual_mem (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) (a : Pair) :
    qual F i a ∈ Icc (0:ℝ) 1 := by
  apply unit_mean
  intro u
  split
  · obtain ⟨h0,h1⟩ := tail_mem h hi (W_nonneg h hr (a.1,u))
    exact ⟨h0,h1.trans (success_mem h hi).2.le⟩
  · simp

theorem survive_mem (h : F.base) (hr : Regular F) {S : Set ℕ} (hS : S ⊆ F.labels)
    (a : Pair) : survive F S a ∈ Icc (0:ℝ) 1 := by
  let := (h.2.2.1.subset (show S ⊆ F.E.G.active from fun _ hj => (hS hj).1)).fintype
  have hn := fun j : S => sub_nonneg.mpr (qual_mem h hr (hS j.2) a).2
  rw [survive, tprod_fintype]
  exact ⟨Finset.prod_nonneg (fun j _ => hn j),
    Finset.prod_le_one₀ (fun j _ => hn j) fun j _ => sub_le_self _ (qual_mem h hr (hS j.2) a).1⟩


/-- Averaging b against the successful draw recovers the probability
of qualifying before the current time, divided by the success chance. -/
theorem qual_draw (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) (a : Pair) :
    qual F i a = F.E.pᵢ i * ∫ x, duration F a x ∂F.draw i := by
  have := draw_prob h hi
  let f := fun x u : ℝ => if u ≤ a.2 then ind (W F (a.1,u) < x) else 0
  have hf : Integrable (Function.uncurry f) ((F.draw i).prod uniform) := by
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall ?_)
    · exact (Measurable.ite (measurableSet_le measurable_snd measurable_const)
        (ind_meas (measurableSet_lt
          ((W_meas hr).comp (measurable_const.prodMk measurable_snd)) measurable_fst))
          measurable_const).aestronglyMeasurable
    · intro x
      simp only [Function.uncurry,f]
      split
      · exact ind_norm _
      · simp
  unfold duration
  rw [integral_integral_swap (f := f) hf, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ≤ a.2
  · simp only [f,hu,↓reduceIte]
    have he : F.normalizeMark (F.d + F.G*W F (a.1,u)) = W F (a.1,u) := by
      rw [Reduction.normalizeMark,add_sub_cancel_left,mul_div_cancel_left₀ _ (scale_pos h).ne']
    have hd := draw_tail h hi (W_nonneg h hr (a.1,u))
    rw [he] at hd
    rw [int_ind _ (p := fun x => W F (a.1,u) < x) measurableSet_Ioi]
    exact (congrArg (F.E.pᵢ i * ·) hd).trans
      (mul_div_cancel₀ _ (success_mem h hi).1.ne') |>.symm
  · simp [f,hu]

end Sharp.Fixed.Loss
