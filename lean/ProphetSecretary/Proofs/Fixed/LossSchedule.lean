module

public import ProphetSecretary.Proofs.Fixed.LossBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Loss


/-! On the unit time interval the thresholds can be taken measurable
and in original units they are nonnegative. Values off the interval
do not enter the averages in fix.tex. -/

variable {F : Reduction}

def Regular (F : Reduction) : Prop :=
  ∃ w : ℝ → ℝ → ℝ, Measurable (Function.uncurry w) ∧
    ∀ z t, t ∈ Icc (0:ℝ) 1 → w z t = F.plan.W z t ∧ 0 ≤ F.threshold z t

private theorem value_nonneg (G : Game) (hj : 0 ≤ G.J) (hb : G.bonus = 0) : 0 ≤ G.V := by
  let r : Policy := fun _ _ _ => False
  have he (u : ℝ) (E : Set Event) : eligible r u E = ∅ := by ext; simp [eligible, r]
  have hf : first ∅ = expiry := by simp [first, firstIn]
  have hg : G.play r = fun _ => expiry := by funext; simp [Game.play, he, hf]
  have hl : G.Legal r := by
    refine ⟨hg.symm ▸ measurable_const, fun e _ => ?_, ?_⟩
    · simp [he]
    · simp [he]
  refine Real.sSup_nonneg' ⟨G.value r, ⟨r,hl,rfl⟩, ?_⟩
  unfold Game.value
  rw [hg]
  apply integral_nonneg
  intro x
  simpa [Game.score, expiry, elapsed, amount, hb] using hj

private theorem affine_nonneg (h : F.base) (he : F.plan = affine F.l F.a)
    (z t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ F.threshold z t := by
  have hl : 0 < F.l := lt_of_lt_of_le (by norm_num) h.2.2.2.2.2.2.1.1
  have hs := sub_nonneg.mpr ht.2
  unfold Reduction.threshold Schedule.W
  rw [he]
  split
  · apply add_nonneg (d_pos h).le
    apply mul_nonneg (scale_pos h).le
    simp only [affine]
    apply div_nonneg _ (mul_nonneg hs hl.le)
    rw [add_sub_assoc]
    apply add_nonneg
    · unfold I
      exact sub_nonneg.mpr ((div_le_iff₀ hl).mpr (by linarith [add_one_le_exp (-F.l*(1-t))]))
    · unfold I
      apply sub_nonneg.mpr
      apply (le_div_iff₀ hl).mpr
      generalize pos (1 - t - F.a) = x
      have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (F.l*x)) (exp_nonneg (-F.l*x))
      rw [← Real.exp_add, show F.l*x + -F.l*x = 0 by ring, exp_zero] at hh
      linarith
  · rw [h.2.2.2.2.2.2.2.2.2.1, ← mul_add]
    apply mul_nonneg (scale_pos h).le
    simp only [affine, I, u, ← add_div]
    have hh := Real.exp_le_exp.mpr (show -F.l * (1-t-F.a) ≤ F.l*F.a by nlinarith)
    exact div_nonneg (by linarith) hl.le

private theorem extend {f : ℝ → ℝ} (hc : ContinuousOn f (Ioc 0 1)) :
    ∃ g : ℝ → ℝ, Measurable g ∧ EqOn g f (Icc 0 1) := by
  refine ⟨(Ioc (0:ℝ) 1).piecewise f (fun _ => f 0),
    hc.measurable_piecewise continuousOn_const measurableSet_Ioc, fun s hs => ?_⟩
  rcases hs.1.eq_or_lt with rfl | h
  · simp
  · exact piecewise_eq_of_mem _ _ _ (show s ∈ Ioc (0:ℝ) 1 from ⟨h,hs.2⟩)

/-- The only input from the time-and-stopping theorem used for the pair bound. -/
def PriceContinuity : Prop :=
  ∀ G : Game, G.Enlarged → G.ν univ < ⊤ → 0 < G.J →
    ∀ S ⊆ G.active, ContinuousOn (G.v S) (Ioc 0 1)

theorem regular (hc : PriceContinuity) (h : F.base) (hp : F.standard) : Regular F := by
  rcases hp with hl | ⟨ν,hν⟩
  · refine ⟨F.plan.W, ?_, fun z t ht => ⟨rfl, affine_nonneg h hl.1 z t ht⟩⟩
    change Measurable (fun x : ℝ × ℝ => F.plan.W x.1 x.2)
    simp only [hl.1, Schedule.W, affine, I, pos]
    apply Measurable.ite (measurableSet_lt measurable_snd (measurable_const.sub measurable_fst)) <;> fun_prop
  let R := restricted F.d ν 1
  obtain ⟨hν,_,⟨B,hB⟩,_,hprice⟩ := hν
  have : IsFiniteMeasure ν := ⟨hν⟩
  have hR : R.Enlarged := by
    refine ⟨⟨max F.d B, (d_pos h).le.trans (le_max_left _ _), zero_le_one,
      fun i _ => ?_, ?_, measure_lt_top ν _, ?_⟩, rfl, ?_⟩
    · change Offer (Measure.dirac F.d) ∧ ∀ᵐ x ∂Measure.dirac F.d, x ≤ max F.d B
      simp [Offer,(d_pos h).le,integrable_dirac]
      infer_instance
    · exact hB.mono fun _ hy => ⟨(d_pos h).le.trans hy.1, hy.2.trans (le_max_right _ _)⟩
    · intro x _
      simp [Game.intensity, R, restricted]
      rw [tsum_eq_single 0 (fun j hj => by simp [hj])]
      simp only [↓reduceIte]
      exact measure_lt_top _ _
    · change ν {0} = 0
      convert ae_iff.mp (show ∀ᵐ y ∂ν, y ≠ 0 from hB.mono fun _ hy =>
        ((d_pos h).trans_le hy.1).ne') using 2
      ext; simp
  have hcont {S : Set ℕ} (hS : S ⊆ R.active) {f : Fn}
      (hf : ∀ s ∈ Ioc (0:ℝ) 1, F.d + F.G*f s = R.v S s) : ContinuousOn f (Ioc 0 1) := by
    refine (((hc R hR hν zero_lt_one S hS).sub (continuousOn_const (c := F.d))).div_const F.G).congr ?_
    intro s hs
    change f s = (R.v S s - F.d) / F.G
    rw [← hf s hs, add_sub_cancel_left, mul_div_cancel_left₀ _ (scale_pos h).ne']
  obtain ⟨U,hU,eU⟩ := extend (hcont (S := {0}) (Subset.rfl) (f := F.plan.U)
    fun s hs => (hprice.2.2 s hs).1)
  obtain ⟨v,hv,ev⟩ := extend (hcont (S := ∅) (empty_subset _) (f := F.plan.v)
    fun s hs => (hprice.2.2 s hs).2.1)
  refine ⟨fun z t => if t < 1-z then U (1-t) else v (1-t), ?_, fun z t ht => ?_⟩
  · exact Measurable.ite (measurableSet_lt measurable_snd (measurable_const.sub measurable_fst))
      (hU.comp (measurable_const.sub measurable_snd)) (hv.comp (measurable_const.sub measurable_snd))
  have hs : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  refine ⟨by simp only [Schedule.W, eU hs, ev hs], ?_⟩
  unfold Reduction.threshold Schedule.W
  rcases hs.1.eq_or_lt with hh | hh
  · rw [← hh]
    split
    · simpa [hprice.1] using (d_pos h).le
    · rw [hprice.2.1,mul_div_cancel₀ _ (scale_pos h).ne']; simp
  obtain ⟨h₁,h₂,_⟩ := hprice.2.2 (1-t) ⟨hh,hs.2⟩
  split
  · rw [h₁]; exact value_nonneg _ (mul_nonneg hh.le zero_le_one) rfl
  · rw [h₂]; exact value_nonneg _ (mul_nonneg hh.le zero_le_one) rfl

end Sharp.Fixed.Loss
