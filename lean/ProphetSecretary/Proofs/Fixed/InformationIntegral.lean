module

public import ProphetSecretary.Proofs.Fixed.InformationRules
public import ProphetSecretary.Proofs.Fixed.Regular
public import ProphetSecretary.Proofs.Games.NextLabels
public import ProphetSecretary.Proofs.Games.LocalFiniteness
public import ProphetSecretary.Proofs.Games.SlotsTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.Fixed.Gain
open Loss Reduction Game

variable {F : Reduction} {A S : Finset ℕ} {s t B : ℝ} {i : ℕ}

namespace Info

def time (w : Sample) := (w.1 0).1
def clock (F : Reduction) (t : ℝ) (w : Sample) := Game.refresh 0 (t,F.d) w
def branch (e : Sample → Event) (f g : Sample → ℝ) (w : Sample) :=
  if (e w).1 < time w then f w else g w
def better (F : Reduction) :=
  branch (fun w => F.E.G.play F.test (0,w)) (paid F.E.G F.test) (fun w =>
    time w + max F.d (F.E.ordinary.v (F.E.ordinary.pending w (time w))
      (max 0 (min 1 (1-time w)))))
def diff (F : Reduction) (t : ℝ) (w : Sample) :=
  better F (clock F t w) - paid F.E.G F.test (clock F t w)

theorem time_ae (h : F.base) : ∀ᵐ w ∂F.E.G.sample, time w ∈ Ioc 0 1 := by
  obtain ⟨B,hB⟩ := h.1.1.1
  exact (times_ae hB).mono fun w hw => hw (point w 0) (Or.inl ⟨0,zero_mem h,rfl⟩)

theorem better_meas_aux (e : Sample → Event) (he : Measurable e)
    (f g : Sample → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hm : Measurable time) :
    Measurable (branch e f g) :=
  Measurable.ite (measurableSet_lt he.fst hm) hf hg

theorem play_meas {G : Game} {r : Policy} (hl : G.Legal r) :
    Measurable (fun w : Sample => G.play r (0,w)) :=
  hl.1.comp (measurable_const.prodMk measurable_id)

theorem pending_meas (h : F.base) :
    Measurable (fun w => time w + max F.d (F.E.ordinary.v (F.E.ordinary.pending w (time w))
      (max 0 (min 1 (1-time w))))) := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have hO : F.E.ordinary.bounded B := bounded_active_subset hB (fun _ hi => hi.1)
  have hν : positiveMarks F.E.ordinary.ν B := by
    change positiveMarks F.E.G.ν B
    simp [positiveMarks,h.2.1]
  have hv := measurable_v_finite hO (bonus_zero h) hν (finite h)
  have hm : Measurable time := ((measurable_pi_apply 0).comp measurable_fst).fst
  have hi : Measurable (fun w : Sample => fun i => time w < (w.1 i).1) :=
    Measurable.of_eval fun i => measurableSet_setOfPred.mp (measurableSet_lt
      hm ((measurable_pi_apply i).comp measurable_fst).fst)
  have hp : Measurable (fun w => F.E.ordinary.v (F.E.ordinary.pending w (time w))
      (max 0 (min 1 (1-time w)))) :=
    by simpa only [Game.pending,Function.comp_def,Pi.sub_apply] using hv.comp (hi.prodMk ((measurable_const (a := (1:ℝ))).sub hm))
  exact hm.add ((measurable_const (a := F.d)).max hp)

theorem better_meas (h : F.base) (hr : Regular F) : Measurable (better F) := by
  have hm : Measurable time := ((measurable_pi_apply 0).comp measurable_fst).fst
  have hl := test_legal h hr
  exact better_meas_aux _ (play_meas hl) _ _ (paid_meas hl) (pending_meas h) hm

theorem better_int (h : F.base) (hr : Regular F) : Integrable (better F) F.E.G.sample := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have := sample_prob hB
  have hO : F.E.ordinary.bounded B := bounded_active_subset hB (fun _ hi => hi.1)
  have hi := paid_int hB (test_legal h hr) (fun _ _ _ => rfl)
  let K := F.d+B+2
  have hK : 0 ≤ K := by have := d_pos h; have := hB.1; unfold K; positivity
  refine (hi.norm.add (integrable_const K)).mono' (better_meas h hr).aestronglyMeasurable ?_
  filter_upwards [time_ae h] with w hw
  change ‖better F w‖ ≤ ‖paid F.E.G F.test w‖ + K
  unfold better branch
  split
  · exact le_add_of_nonneg_right hK
  refine le_trans ?_ (le_add_of_nonneg_left (norm_nonneg _))
  have hv := V_upper (bounded_subset hO (F.E.ordinary.pending w (time w)) (rem_mem (time w)))
  change F.E.ordinary.v _ _ ≤ B + _*F.E.G.J + |F.E.G.bonus| at hv
  rw [rate_one h,bonus_zero h,mul_one,abs_zero,add_zero] at hv
  have hd := d_pos h
  have hb := hB.1
  rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg hw.1.le (le_max_of_le_left hd.le))]
  unfold K
  rw [add_max]
  exact max_le (by linarith [hw.2]) (by linarith [hw.2,(rem_mem (time w)).2])

theorem clock_map (h : F.base) :
    MeasurePreserving (Function.uncurry (clock F)) (uniform.prod F.E.G.sample) F.E.G.sample := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have := sample_prob hB
  have := clocks_prob hB
  have hp : MeasurePreserving (fun t => (t,F.d)) uniform (F.E.G.clocks 0) := by
    refine ⟨by fun_prop,?_⟩
    rw [clocks,ite_eq_left (zero_mem h),zero_law h,Measure.prod_dirac]
  exact (refresh_map hB 0).comp (hp.prod (MeasurePreserving.id _))

theorem diff_int (h : F.base) (hr : Regular F) :
    Integrable (Function.uncurry (diff F)) (uniform.prod F.E.G.sample) := by
  obtain ⟨B,hB⟩ := h.1.1.1
  exact (clock_map h).integrable_comp_of_integrable ((better_int h hr).sub
    (paid_int hB (test_legal h hr) (fun _ _ _ => rfl)))

theorem gain_eq (h : F.base) (hr : Regular F) :
    F.gain = ∫ t, ∫ w, diff F t w ∂F.E.G.sample ∂uniform := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have := sample_prob hB
  have hb : F.improvement =ᵐ[F.E.G.sample] better F := by
    filter_upwards [time_ae h] with w hw
    simp only [better,branch,paid,rem_eq (Ioc_subset_Icc_self hw)]
    rfl
  have hl := test_legal h hr
  rw [gain,integral_congr_ae hb,copy,← paid_value hB hl (fun _ _ _ => rfl),
    ← integral_sub (better_int h hr) (paid_int hB hl (fun _ _ _ => rfl)),
    ← integral_pull (clock_map h) (g := fun w => better F w-paid F.E.G F.test w)
      ((better_meas h hr).sub (paid_meas hl))]
  exact integral_prod _ (diff_int h hr)

end Info
end Sharp.Fixed.Gain
