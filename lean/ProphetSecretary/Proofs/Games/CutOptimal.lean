module

public import ProphetSecretary.Proofs.Games.CutDecisions
public import ProphetSecretary.Proofs.Games.Terminal

/-! Pass from the finite stopping problem to all pending labels and streams.
First fix the end of the initial interval, then send it to one, and finally
let the terminal mark threshold tend to zero. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cut
open Game
variable {G : Game} {B t x : ℝ}

theorem count_le (h : G.bounded B) (hx : 0 ≤ x) (hc : G.intensity (Ioi x) < ⊤) (m : ℕ) :
    (cut G m).count x ≤ G.count x := by
  apply ENNReal.toReal_mono hc.ne
  simp only [intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi]
  refine add_le_add (Measure.restrict_le_self _) (tsum_le_tsum fun i => ?_)
  by_cases hi : i ∈ (cut G m).active
  · have hi' : i ∈ G.active := hi.1
    rw [ite_eq_left hi,ite_eq_left hi']
    simp only [Measure.restrict_apply measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hx)]
    change (G.law i).map (rnd m) (Ioi x) ≤ _
    rw [Measure.map_apply (rnd_meas _) measurableSet_Ioi]
    apply measure_mono_ae
    filter_upwards [(h.2.2.1 i hi').1.2.1] with y hy hy'
    exact lt_of_lt_of_le hy' (rnd_le m hy)
  · simp [hi]

theorem same_first {E F : Set Event} (ht : t < 1)
    (he : {e ∈ E | e.1 ≤ t} = {e ∈ F | e.1 ≤ t}) (hfst : (first E).1 ≤ t) :
    first E = first F := by
  have hh {A D : Set Event} (hs : {e ∈ A | e.1 ≤ t} = {e ∈ D | e.1 ≤ t})
      {a : Event} (ha : firstIn A a) (hat : a.1 ≤ t) : firstIn D a := by
    refine ⟨(show a ∈ {e ∈ D | e.1 ≤ t} from hs ▸ ⟨ha.1,hat⟩).1,fun b hb => ?_⟩
    by_cases hbt : b.1 ≤ t
    · exact ha.2 b (show b ∈ {e ∈ A | e.1 ≤ t} from hs.symm ▸ ⟨hb,hbt⟩).1
    · exact hat.trans (not_le.mp hbt).le
  by_cases hu : ∃! a, firstIn E a
  · have hf : firstIn E (first E) := by
      rw [first,dite_eq_left hu]
      exact hu.exists.choose_spec
    have hg := hh he hf hfst
    have hv : ∃! a, firstIn F a :=
      ⟨_,hg,fun a ha => hu.unique (hh he.symm ha ((ha.2 _ hg.1).trans hfst)) hf⟩
    exact hv.unique hg (by rw [first,dite_eq_left hv]; exact hv.exists.choose_spec)
  · rw [first,dite_eq_right hu] at hfst
    norm_num [expiry] at hfst
    linarith

def initial (G : Game) (t : ℝ) :=
  ∫ z, before t G (G.play G.optimal z) ∂uniform.prod G.sample

theorem initial_tends (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (hn : ∀ᵐ w ∂G.sample, ∀ e ∈ G.events w, amount e ≠ priceAt G w e)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun m => initial (cut G m) t) atTop (𝓝 (initial G t)) := by
  have := sample_prob h
  let f := fun (m : ℕ) (z : ℝ × Sample) =>
    before t (cut G m) ((cut G m).play (cut G m).optimal (z.1,out m z.2))
  have hl (m : ℕ) := legal_opt (bounded h m) hb hJ
  have mp (m : ℕ) := (MeasurePreserving.id uniform).prod (out_map h m)
  have he (m : ℕ) : initial (cut G m) t = ∫ z, f m z ∂uniform.prod G.sample :=
    (integral_pull (mp m) (g:=fun z => before t (cut G m)
      ((cut G m).play (cut G m).optimal z)) ((measurable_before t _).comp (hl m).1)).symm
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => B+G.J)
    (fun m => ((measurable_before t _).comp ((hl m).1.comp (mp m).measurable)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro m
    filter_upwards [(mp m).quasiMeasurePreserving.ae
      (score_bounds_ae (bounded h m) (cut G m).optimal)] with z hz
    rw [Real.norm_eq_abs]
    simp only [show (cut G m).bonus = 0 from hb,abs_zero,add_zero] at hz
    unfold f before
    split
    · exact hz
    · exact (abs_of_nonneg h.2.1).le.trans (le_add_of_nonneg_left h.1)
  · filter_upwards [(measurePreserving_snd (μ := uniform)).quasiMeasurePreserving.ae
      (agree_before h hb hJ hn ht)] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz] with m hm
    change before t G (first (accepted G z.2)) =
      before t G (first (accepted (cut G m) (out m z.2)))
    by_cases ha : (first (accepted G z.2)).1 ≤ t
    · rw [same_first ht.2 hm.symm ha]
    by_cases hc : (first (accepted (cut G m) (out m z.2))).1 ≤ t
    · rw [same_first ht.2 hm hc]
    simp only [before,ite_eq_right ha,ite_eq_right hc]


theorem V_tends (h : G.bounded B) (hb : G.bonus = 0) :
    Tendsto (fun m => (cut G m).V) atTop (𝓝 G.V) := by
  have ht := (tendsto_const_nhds (x:=G.V)).sub (error_limit h)
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun m => sub_le_iff_le_add.mpr ?_) (V_le h hb)
  simpa only [error,← add_assoc] using le_cut h hb m

theorem optimal_of_finite (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (hn : ∀ᵐ w ∂G.sample, ∀ e ∈ G.events w, amount e ≠ priceAt G w e)
    (hf : ∀ m, (cut G m).value (cut G m).optimal = (cut G m).V) :
    G.value G.optimal = G.V := by
  have hl := legal_opt h hb hJ
  apply le_antisymm (value_le_V h hl)
  have he (x : ℝ) (hx : 0 < x) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      G.V ≤ G.value G.optimal + 2 * (B*(1-t)*G.count x + x + G.J*(1-t)) := by
    let d := B*(1-t)*G.count x + x + G.J*(1-t)
    have hu : G.V ≤ initial G t + d := by
      refine le_of_tendsto_of_tendsto (V_tends h hb) ((initial_tends h hb hJ hn ht).add_const d)
        (.of_forall fun m => ?_)
      have hv := (abs_le.mp (before_error (bounded h m) hb
        (legal_opt (bounded h m) hb hJ) ht hx)).2
      rw [hf m] at hv
      have hc := mul_le_mul_of_nonneg_left (count_le h hx.le (h.2.2.2.2.2 x hx) m)
        (mul_nonneg h.1 (sub_nonneg.mpr ht.2.le))
      exact sub_le_iff_le_add'.mp (hv.trans (add_le_add (add_le_add hc le_rfl) le_rfl))
    have hw : -d ≤ G.value G.optimal - initial G t := (abs_le.mp (before_error h hb hl ht hx)).1
    change G.V ≤ G.value G.optimal + 2*d
    linarith only [hu,hw]
  have hx (x : ℝ) (hx : 0 < x) : G.V ≤ G.value G.optimal + 2*x := by
    have hh : Tendsto (fun t => G.value G.optimal + 2*(B*(1-t)*G.count x+x+G.J*(1-t)))
        (𝓝[<] (1:ℝ)) (𝓝 (G.value G.optimal + 2*x)) := by
      have hz : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
          (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(1:ℝ)) (s:=Iio 1)))
      simpa using ((((hz.const_mul B).mul_const (G.count x) |>.add_const x).add
        (hz.const_mul G.J)).const_mul 2).const_add (G.value G.optimal)
    exact ge_of_tendsto hh (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun t ht => he x hx t ht)
  have hg : Tendsto (fun x : ℝ => G.value G.optimal + 2*x) (𝓝[>] 0) (𝓝 (G.value G.optimal)) := by
    simpa using (show ContinuousWithinAt (fun x : ℝ => G.value G.optimal + 2*x) (Ioi 0) 0 from
      (by fun_prop : Continuous (fun x : ℝ => G.value G.optimal + 2*x)).continuousWithinAt).tendsto
  exact ge_of_tendsto hg (mem_of_superset self_mem_nhdsWithin fun x hxx => hx x hxx)

end Sharp.PS.Cut
