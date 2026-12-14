module

public import ProphetSecretary.Proofs.Games.WindowData
public import ProphetSecretary.Proofs.Games.Rate
import all ProphetSecretary.Proofs.Games.ProphetLabel

/-! Adding back the distinguished label restores the entire law of the
prophet's maximum. The same factorization will give the percentile of a
retained label without having to order the other labels. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Window
open Game Prices Windows

variable {E : Normal} {n i m : ℕ} {G : Game} {B x : ℝ} {D : Fin m}

theorem cdf_label (hb : G.bounded B) (hi : i ∈ G.active) (x : ℝ) :
    prob G.sample (fun w => G.M w ≤ x) =
      (G.law i).real (Iic x) * prob G.sample (fun w => G.rivals (i+1) w ≤ x) := by
  have := sample_prob hb
  have := (hb.2.2.1 i hi).1.1
  have hm : MeasurePreserving (fun z => refresh i z.1 z.2)
      ((uniform.prod (G.law i)).prod G.sample) G.sample := by
    simpa only [clocks,ite_eq_left hi] using refresh_map hb i
  unfold prob
  rw [← hm.measureReal_preimage (s := {w | G.M w ≤ x})
    (measurableSet_le G.measurable_M measurable_const).nullMeasurableSet]
  let R := {w | G.rivals (i+1) w ≤ x}
  trans ((uniform.prod (G.law i)).prod G.sample).real ((univ ×ˢ Iic x) ×ˢ R)
  · apply measureReal_congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Prophet.rival_bounds hb i)] with z hz
    have H := Prophet.refresh_events hi (G.law i) z.1 z.2
    rw [show G.change i (G.law i) = G by simp [change]] at H
    change (G.M (refresh i z.1 z.2) ≤ x) ↔ ((z.1.1 ∈ (univ : Set ℝ) ∧ z.1.2 ≤ x) ∧ G.rivals (i+1) z.2 ≤ x)
    rw [M,H,maximum,image_insert_eq,insert_comm,csSup_insert hz.1 (insert_nonempty _ _)]
    change (max z.1.2 ((G.without (i+1)).M z.2) ≤ x) ↔ _
    rw [← Prophet.rivals_eq]
    simp
  · rw [measureReal_prod_prod,measureReal_prod_prod,probReal_univ,one_mul]

theorem cdf_normal (h : E.valid) (x : ℝ) :
    prob E.G.sample (fun w => E.G.M w ≤ x) = E.D.real (Iic x) * E.F x := by
  rw [cdf_label (Area.bound h) (Area.active h)]
  congr 1
  simp only [zero_add,Area.rivals]
  exact (Area.project h).measureReal_preimage
    (s := {w | E.O w ≤ x}) (measurableSet_le E.ordinary.measurable_M measurable_const).nullMeasurableSet

theorem finite_cdf (hb : G.bounded B) (hz : G.ν = 0)
    {A : Finset ℕ} (hA : (A : Set ℕ) = G.active) (hx : 0 ≤ x) :
    prob G.sample (fun w => G.M w ≤ x) = ∏ i ∈ A, (G.law i).real (Iic x) := by
  have : IsFiniteMeasure G.ν := by rw [hz]; infer_instance
  rw [maximum_cdf hb hx,hz,← hA]
  change (∏' i : A, (1-(G.law i).real (Ioi x))) * exp (-(0 : Law).real (Ioi x)) = _
  rw [A.tprod_subtype (fun i => 1-(G.law i).real (Ioi x))]
  rw [show (0 : Law).real (Ioi x) = 0 by simp,neg_zero,exp_zero,mul_one]
  refine Finset.prod_congr rfl fun i hi => ?_
  have := (hb.2.2.1 i (hA ▸ Finset.mem_coe.mpr hi)).1.1
  rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,sub_sub_cancel]

theorem approx_cdf (h : E.valid) (hn : 1 ≤ n) (hx : 0 ≤ x) :
    (∏ i ∈ (finite_approx E n).toFinset, ((approx E n).law i).real (Iic x)) = E.F x := by
  rw [← finite_cdf (Approx.approx_bound h hn) rfl (finite_approx E n).coe_toFinset hx]
  have he := congrArg (fun μ : Law => μ.real (Iic x)) (Approx.maximum_eq h n hn)
  simp only [measureReal_def,Measure.map_apply (approx E n).measurable_M measurableSet_Iic,
    Measure.map_apply E.ordinary.measurable_M measurableSet_Iic,Normal.O] at he
  exact he

theorem full_cdf (h : E.valid) (hn : 1 ≤ n) (hx : 0 ≤ x) :
    prob (full E n).sample (fun w => (full E n).M w ≤ x) =
    prob E.G.sample (fun w => E.G.M w ≤ x) := by
  have hf := finite_approx E n
  have ha : (↑(insert (principal n) hf.toFinset) : Set ℕ) = (full E n).active := by
    rw [Finset.coe_insert,hf.coe_toFinset]; rfl
  rw [finite_cdf (full_bound h hn) rfl ha hx,
    Finset.prod_insert (mt hf.mem_toFinset.mp (fresh E n)),main_law,cdf_normal h,
    ← approx_cdf h hn hx]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [other_law (hf.mem_toFinset.mp hi)]

theorem prophet (h : E.valid) (hn : 1 ≤ n) : (full E n).P = E.G.P := by
  let G := full E n
  have := sample_prob (full_bound h hn)
  have := sample_prob (Area.bound h)
  have he : G.sample.map G.M = E.G.sample.map E.G.M := by
    apply Measure.ext_of_Iic
    intro x
    rcases lt_or_ge x 0 with hx|hx
    · rw [Slots.maximum_Iic_neg _ hx, Slots.maximum_Iic_neg _ hx]
    have hr := full_cdf h hn hx
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [Measure.map_apply G.measurable_M measurableSet_Iic,
      Measure.map_apply E.G.measurable_M measurableSet_Iic]
    exact hr
  have hj : G.J = E.G.J := rfl
  change G.P = _
  rw [P,P,hj,← integral_map G.measurable_M.aemeasurable (f := fun x => x) measurable_id.aestronglyMeasurable,
    he,integral_map E.G.measurable_M.aemeasurable (f := fun x => x) measurable_id.aestronglyMeasurable]

end Sharp.PS.Window
