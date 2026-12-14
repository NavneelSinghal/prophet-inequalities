module

public import ProphetSecretary.Proofs.Prices.EarlyLimit
public import ProphetSecretary.Proofs.Prices.EarlyReach
public import ProphetSecretary.Proofs.Prices.EarlySmooth
public import ProphetSecretary.Proofs.Prices.AreaMass
public import ProphetSecretary.Proofs.Games.TrialDerivative
public import ProphetSecretary.Proofs.Games.ProphetLabel
public import ProphetSecretary.Proofs.Games.CalMinimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Proposing the top support point, ran.tex 1035–1067.
The correction to the original value is A(b) − E A(D) since all proposals
reach exactly the same histories. Calibration equates this difference
with c times the corresponding change in the prophet's value. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Early
open Game PS PS.Flow Area
variable {E : Normal} {p q : ℝ}

theorem weighted (h : E.valid) (hb : E.d < top E) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p + q*(top E+1/2-E.G.V) - cost E.G (weight (data E) p q) ≤
      Trial.pay E.G E.G E.G 1 (proposal E.D (top E) p q) := by
  obtain ⟨f,hf,hl,ht⟩ := smooth_cost h hb hp hq
  exact le_of_tendsto (ht.const_sub _) (.of_forall fun n => smooth_bound h (hf n) (hl n))

theorem pre_cost (h : E.valid) (hb : E.d < top E) :
    pre E ≤ cost E.G (weight (data E) 1 0) := by
  have hp := weighted h hb zero_le_one le_rfl
  have he : proposal E.D (top E) 1 0 = fun _ => 1 := by ext; simp [proposal]
  rw [he,reach h,zero_mul,add_zero] at hp
  exact (sub_le_sub_iff_left _).mp hp

private theorem benchmark (h : E.valid) :
    E.G.P = 1 + (E.Mo + ∫ x, E.G.excess 1 x ∂E.D) := by
  obtain ⟨ho,hu⟩ := (bound h).2.2.1 0 (active h)
  have he := Prophet.change_P (bound h) (active h) ho hu
  have hr : (∫ w, E.G.rivals 1 w ∂E.G.sample) = E.Mo := by
    simp_rw [Area.rivals]
    exact integral_pull (project h) (show Measurable E.O from E.ordinary.measurable_M)
  have hc : E.G.change 0 (E.G.law 0) = E.G := by simp [Game.change]
  rw [hc,h.2.1] at he
  change E.G.P = 1 + ((∫ w, E.G.rivals 1 w ∂E.G.sample) + ∫ x, E.G.excess 1 x ∂E.D) at he
  rwa [hr] at he

private theorem benchmark_b (h : E.valid) :
    E.Mo + E.G.excess 1 (top E) = top E + ∫ w, pos (E.O w-top E) ∂E.ordinary.sample := by
  have := sample_prob (obound h)
  have hu : Integrable E.O E.ordinary.sample := integrable_M (obound h)
  have hi : Integrable (fun w => pos (E.O w-top E)) E.ordinary.sample :=
    (hu.sub (integrable_const _)).pos_part
  rw [Normal.Mo,excess h,← integral_add hu (excess_int h _)]
  have he : (∫ _ : Sample, top E ∂E.ordinary.sample) = top E := by simp
  refine Eq.trans ?_ (congrArg (· + ∫ w, pos (E.O w-top E) ∂E.ordinary.sample) he)
  rw [← integral_add (integrable_const _) hi]
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  simp only [pos]
  rcases le_total (E.O w) (top E) with hl | hl
  · rw [max_eq_left (sub_nonneg.mpr hl),max_eq_right (sub_nonpos.mpr hl)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr hl),max_eq_left (sub_nonneg.mpr hl)]
    ring

theorem proposal_value (h : E.valid) :
    E.G.V + (E.G.A 1 (top E) - ∫ x, E.G.A 1 x ∂E.D) =
      c * (1 + top E + ∫ w, pos (E.O w-top E) ∂E.ordinary.sample) := by
  have := D_prob h
  obtain ⟨ho,hu⟩ := (bound h).2.2.1 0 (active h)
  have hm : ∀ᵐ y ∂E.D, y ∈ Icc 0 E.G.V := ho.2.1.and hu
  have he : E.G.gap 1 (top E) = ∫ x, E.G.gap 1 x ∂E.D :=
    ((cal h).1 0 (active h)).2.1 _ (top_support h)
  rw [Cal.gap_int h.1 1 hm,gap] at he
  have hv := h.1.2.2
  rw [benchmark h] at hv
  linarith only [he,hv,congrArg (c * ·) (benchmark_b h)]

theorem proposal_payment (h : E.valid) :
    Trial.pay E.G E.G E.G 1 (proposal E.D (top E) 0 1) =
      (E.G.A 1 (top E) - ∫ x, E.G.A 1 x ∂E.D) - reject E := by
  have ho : Offer E.D := ((bound h).2.2.1 0 (active h)).1
  have := ho.1
  let μ := Measure.dirac (top E)
  have hi : Integrable id μ := integrable_dirac (by simp)
  have he : proposal E.D (top E) 0 1 =
      fun x => (gain μ x - gain E.D x) - pos (x-top E) := by
    ext x
    simp only [proposal,zero_add,one_mul,μ,gain,integral_dirac,pos]
    rcases le_total x (top E) with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
  have hc : Continuous (fun x => pos (x-top E)) := by unfold pos; fun_prop
  rw [he,pay_sub (g := fun x => gain μ x - gain E.D x) (regular_game h) h.2.1 ((gain_cont μ hi).sub (gain_cont E.D ho.2.2)) hc]
  change Trial.pay E.G E.G E.G 1 (Trial.delta μ E.D) - reject E = _
  rw [Trial.delta_pay (bound h) h.1.1.2.1 1 hi ho.2.2]
  simp only [μ,integral_dirac]

theorem loss_cost (h : E.valid) (hb : E.d < top E) :
    1/2-c+(1-c)*top E ≤ cost E.G (weight (data E) 0 1) +
      c*(∫ w, pos (E.O w-top E) ∂E.ordinary.sample) - reject E := by
  have hw := weighted h hb le_rfl zero_le_one
  rw [proposal_payment h] at hw
  linarith only [hw,proposal_value h]

end Sharp.Prices.Early
