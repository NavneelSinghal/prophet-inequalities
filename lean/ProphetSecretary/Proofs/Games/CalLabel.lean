module

public import ProphetSecretary.Proofs.Games.CalLabelLaw

/-! Selection and winning probabilities for a calibrated label. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cal
open Game Label

variable {G : Game} {i : ℕ} {B : ℝ}

private def win (G : Game) (i : ℕ) (A : Set ℝ) (strict : Prop) :=
  {w : Sample | (w.1 i).2 ∈ A ∧ (w.1 i).2 = G.M w ∧
    (strict → G.rivals (i+1) w < (w.1 i).2)}

private theorem win_meas (G : Game) (i : ℕ) {A : Set ℝ} (hA : MeasurableSet A) (q : Prop) :
    MeasurableSet (win G i A q) := by
  have hm : Measurable (fun w : Sample => (w.1 i).2) :=
    ((measurable_pi_apply i).comp measurable_fst).snd
  have hl : MeasurableSet {w : Sample | q → G.rivals (i+1) w < (w.1 i).2} := by
    by_cases hq : q
    · simpa only [hq,true_implies] using measurableSet_lt (Prophet.rivals_meas G i) hm
    · simp [hq]
  exact (hm hA).inter ((measurableSet_eq_fun hm G.measurable_M).inter hl)

private theorem win_mass (h : G.bounded B) (hi : i ∈ G.active)
    (hm : ∀ᵐ w ∂G.sample, 0 < G.M w) (A : Set ℝ) (q : Prop) :
    ∀ᵐ x ∂G.law i, mass G i (win G i A q) x =
      if x ∈ A ∧ 0 < x then G.sample {w | G.rivals (i+1) w ≤ x ∧ (q → G.rivals (i+1) w < x)}
      else 0 := by
  have := sample_prob h
  have := (h.2.2.1 i hi).1.1
  have hd := Measure.ae_ae_of_ae_prod ((put_map h hi).quasiMeasurePreserving.ae hm)
  filter_upwards [Measure.ae_ae_of_ae_prod hd] with x hx
  let E := {w | G.rivals (i+1) w ≤ x ∧ (q → G.rivals (i+1) w < x)}
  have hE : MeasurableSet E := by
    have hl : MeasurableSet {w : Sample | q → G.rivals (i+1) w < x} := by
      by_cases hq : q
      · simpa only [hq,true_implies] using
          (measurableSet_lt (Prophet.rivals_meas G i) (measurable_const (a := x)))
      · simp [hq]
    exact (measurableSet_le (Prophet.rivals_meas G i) measurable_const).inter hl
  let S := if x ∈ A ∧ 0 < x then E else ∅
  have hS : MeasurableSet S := by unfold S; split; exact hE; exact MeasurableSet.empty
  have hmass : mass G i (win G i A q) x = ∫⁻ _t, G.sample S ∂uniform := by
    apply lintegral_congr_ae
    filter_upwards [hx] with t ht
    rw [← setLIntegral_one,← lintegral_indicator hS]
    apply lintegral_congr_ae
    filter_upwards [ht,amounts_bounded h] with w hw hw'
    obtain ⟨hv,hr⟩ := fresh_max hi x t w hw' h.1
    change 0 < G.M (refresh i (t,x) w) at hw
    rw [hv] at hw
    have he : refresh i (t,x) w ∈ win G i A q ↔ w ∈ S := by
      simp only [win,mem_ofPred_eq,hv,hr,show (refresh i (t,x) w).1 i = (t,x) from
        Function.update_self ..]
      unfold S
      split
      · rename_i hax
        simp [E,hax.1,eq_comm (a := x)]
      · rename_i hax
        exact iff_of_false (fun hh => hax ⟨hh.1,hh.2.1.symm ▸ hw⟩) (notMem_empty _)
    simp only [indicator,he]
  rw [hmass,lintegral_const,measure_univ,mul_one]
  unfold S E
  split <;> simp

private theorem chosen_win (h : G.Extremal) (hc : 0 < c)
    (hm : ∀ᵐ w ∂G.sample, 0 < G.M w) (hi : i ∈ G.active) (hh : Match G (i+1))
    {A : Set ℝ} (hA : MeasurableSet A) (q : Prop) :
    G.selected (i+1) A = c * G.sample.real (win G i A q) := by
  obtain ⟨B,hb⟩ := h.1.1
  have := sample_prob hb
  have hl := Cut.legal_opt hb h.1.2.1 h.2.1
  have he : G.sample (chosen G i A) = ENNReal.ofReal c * G.sample (win G i A q) := by
    rw [total hb hi (chosen_meas hl i hA),total hb hi (win_meas G i hA q),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [chosen_mass hb h.1.2.1 hi A,win_mass hb hi hm A q,
      support_ae (G.law i),(hb.2.2.1 i hi).1.2.1] with x hs hw hx hx0
    rw [hs,hw]
    rcases hx0.eq_or_lt with rfl|hp
    · simp [(A_zero hb h.1.2.1 (i+1)).2]
    by_cases ha : x ∈ A
    · have hR : G.R (i+1) x = c * G.sample.real
          {w | G.rivals (i+1) w ≤ x ∧ (q → G.rivals (i+1) w < x)} := by
        by_cases hq : q
        · simpa [hq,prob,and_iff_right_of_imp (show ∀ {a : ℝ}, a < x → a ≤ x from fun h => h.le)]
            using (hh x hp hx).1
        · simpa [hq,prob] using (hh x hp hx).2
      rw [ite_eq_left ha,ite_eq_left ⟨ha,hp⟩,hR,ENNReal.ofReal_mul hc.le,measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · simp [ha]
  change (G.sample (chosen G i A)).toReal = _
  rw [he,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le]
  rfl

theorem label_selected (h : G.Extremal) (hc : 0 < c) (hm : ∀ᵐ w ∂G.sample, 0 < G.M w)
    (i : ℕ) (hi : i ∈ G.active) (hh : Match G (i+1)) :
    (∀ A, MeasurableSet A → G.selected (i+1) A = c * G.won (i+1) A) ∧
      ∀ᵐ w ∂G.sample, (w.1 i).2 = G.M w → G.rivals (i+1) w < (w.1 i).2 := by
  constructor
  · intro A hA
    rw [chosen_win h hc hm hi hh hA False]
    have he : win G i A False =
        {w | ∃ e ∈ G.events w, amount e = G.M w ∧ source e = i+1 ∧ amount e ∈ A} := by
      ext w
      constructor
      · rintro ⟨ha,hx,_⟩
        exact ⟨_,.inl ⟨i,hi,rfl⟩,hx,rfl,ha⟩
      · rintro ⟨e,he,hx,hs,ha⟩
        rw [label_eq he hs] at hx ha
        exact ⟨ha,hx,False.elim⟩
    rw [he]
    rfl
  · obtain ⟨B,hb⟩ := h.1.1
    have := sample_prob hb
    have he := mul_left_cancel₀ hc.ne' ((chosen_win h hc hm hi hh MeasurableSet.univ True).symm.trans
      (chosen_win h hc hm hi hh MeasurableSet.univ False))
    have he' : G.sample (win G i univ True) = G.sample (win G i univ False) := by
      simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
        congrArg ENNReal.ofReal he
    have hsub : win G i univ True ⊆ win G i univ False :=
      fun w hw => ⟨hw.1,hw.2.1,False.elim⟩
    have ha := ae_eq_of_subset_of_measure_ge hsub he'.ge
      (win_meas G i MeasurableSet.univ True).nullMeasurableSet (measure_ne_top _ _)
    filter_upwards [ha] with w hw hx
    exact hw.mpr ⟨mem_univ _,hx,False.elim⟩ |>.2.2 trivial

end Sharp.PS.Cal
