module

public import ProphetSecretary.Proofs.Games.CalMeas
public import ProphetSecretary.Proofs.Games.CalMecke
public import ProphetSecretary.Proofs.Games.CalLabelInsert
public import ProphetSecretary.Proofs.Games.CalLabelR
public import ProphetSecretary.Proofs.Games.CalMinimum
public import ProphetSecretary.Proofs.Games.SlotsDistinct

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cal
open Game
variable {G : Game} {B x : ℝ} {j : ℕ} {μ : Law}

theorem apart (h : G.bounded B) (t : ℝ) :
    ∀ᵐ w ∂G.sample, ∀ e ∈ G.events w, e.1 ≠ t := by
  have hn : ∀ᵐ u ∂uniform, u ≠ t := by rw [ae_iff]; simp [uniform]
  have hu (i : Ticket) : ∀ᵐ w ∂G.sample, (readEvent w i).1 ≠ t := by
    rcases i with a|⟨k,b⟩
    · have := clocks_prob h
      have := batches_prob h
      exact ((clock_fst h a).comp ((measurePreserving_eval_infinitePi G.clocks a).comp
        measurePreserving_fst)).quasiMeasurePreserving.ae hn
    · exact ((batch_time h k b).comp (batch_marginal h k)).quasiMeasurePreserving.ae hn
  filter_upwards [ae_all_iff.mpr hu] with w hw e he
  obtain ⟨i,_,rfl⟩ := mem_events.mp he
  exact hw i

theorem fresh (h : G.bounded B) (e : Event) :
    ∀ᵐ w ∂G.sample, e ∉ G.events w ∧ (insert e (G.events w)).InjOn Prod.fst := by
  filter_upwards [apart h e.1, times_distinct h] with w ha hd
  refine ⟨fun he => ha e he rfl,?_⟩
  rintro a (rfl|ha') b (rfl|hb') he
  · rfl
  · exact (ha _ hb' he.symm).elim
  · exact (ha _ ha' he).elim
  · exact hd ha' hb' he

theorem sFinite_stream (h : G.bounded B) : SFinite G.ν := by
  have := band_finite h
  have he : G.ν = Measure.sum (fun k => G.ν.restrict (band k)) := by
    rw [← Measure.restrict_iUnion band_disjoint band_measurable,band_cover,
      Measure.restrict_eq_self_of_ae_mem (h.2.2.2.1.mono fun _ hx => hx.1)]
  rw [he]
  infer_instance

abbrev Test := Set Event → Event → ℝ≥0∞

def total (G : Game) (F : Test) :=
  ∫⁻ w, streamSum w (F (G.events w)) ∂G.sample

def added (G : Game) (F : Test) (x : ℝ) :=
  ∫⁻ t, ∫⁻ w, F (insert (t,0,x) (G.events w)) (t,0,x) ∂G.sample ∂uniform

structure Observable (G : Game) (F : Test) : Prop where
  full : Measurable (fun z : Sample × Event => F (G.events z.1) z.2)
  ins : Measurable (fun z : Sample × Event => F (insert z.2 (G.events z.1)) z.2)

theorem total_added (h : G.bounded B) {F : Test} (hf : Observable G F) :
    total G F = ∫⁻ x, added G F x ∂G.ν := by
  have := sample_prob h
  have := sFinite_stream h
  rw [total,mecke h hf.full hf.ins]
  refine lintegral_prod_symm _ ?_
  have hp : Measurable point := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hm : Measurable (Function.uncurry (fun w : Sample => fun p : ℝ × ℝ =>
      F (insert (point p) (G.events w)) (point p))) :=
    hf.ins.comp (measurable_fst.prodMk (hp.comp measurable_snd))
  exact hm.lintegral_prod_left.aemeasurable


def flag (P : Prop) : ℝ≥0∞ := if P then 1 else 0
def tie : Test := fun E a => flag (rival E a = amount a)
def win (A : Set ℝ) : Test := fun E a => flag (amount a = maximum E ∧ amount a ∈ A)
def sel (G : Game) (A : Set ℝ) : Test := fun E a => flag (choice G E = a ∧ amount a ∈ A)

theorem flag_meas {Ω : Type} [MeasurableSpace Ω] {P : Ω → Prop}
    (h : MeasurableSet {z | P z}) : Measurable fun z => flag (P z) :=
  Measurable.ite h measurable_const measurable_const

theorem flag_mass {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → Prop}
    (h : MeasurableSet {z | P z}) : (∫⁻ z, flag (P z) ∂μ) = μ {z | P z} :=
  lintegral_indicator_one h

theorem obs_tie (G : Game) : Observable G tie := by
  refine ⟨flag_meas (measurableSet_eq_fun (measurable_rival G) measurable_snd.snd.snd),?_⟩
  have he (E : Set Event) (e : Event) : rival (insert e E) e = rival E e := by
    unfold rival
    congr 1
    ext a
    simp
  simp only [tie,he]
  exact flag_meas (measurableSet_eq_fun (measurable_rival G) measurable_snd.snd.snd)

variable {A : Set ℝ}

theorem obs_win (G : Game) (ha : MeasurableSet A) : Observable G (win A) :=
  ⟨flag_meas ((measurableSet_eq_fun measurable_snd.snd.snd
    (G.measurable_M.comp measurable_fst)).inter (measurable_snd.snd.snd ha)),
   flag_meas ((measurableSet_eq_fun measurable_snd.snd.snd
    (measurable_max G)).inter (measurable_snd.snd.snd ha))⟩

theorem obs_sel (h : G.bounded B) (hb : G.bonus = 0) (hj : 0 < G.J)
    (ha : MeasurableSet A) : Observable G (sel G A) := by
  have hm : Measurable G.picked :=
    (Cut.legal_opt h hb hj).1.comp (measurable_const.prodMk measurable_id)
  exact ⟨flag_meas ((measurableSet_eq_fun (hm.comp measurable_fst)
      measurable_snd).inter (measurable_snd.snd.snd ha)),
    flag_meas ((measurableSet_eq_fun (measurable_choice h hb)
      measurable_snd).inter (measurable_snd.snd.snd ha))⟩


theorem added_sel (h : G.bounded B) (hb : G.bonus = 0) (A : Set ℝ) (x : ℝ) :
    added G (sel G A) x = if x ∈ A then ENNReal.ofReal (G.R 0 x) else 0 := by
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx,R_lintegral h hb,added]
    apply lintegral_congr_ae
    filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Ioc] with t ht
    apply lintegral_congr_ae
    filter_upwards [fresh h (t,0,x)] with w hw
    have hu := picked_insert G (j:=0) (x:=x) (w:=w) ht
      (by simp : insert (t,0,x) (G.events w) = _) (by simpa using hw.1) hw.2
    simp only [sel,flag,choice,hu,amount,hx,and_true]
  · simp [added,sel,flag,amount,hx]

theorem added_win (h : G.bounded B) (A : Set ℝ) (x : ℝ) :
    added G (win A) x = if x ∈ A then G.sample {w | G.M w ≤ x} else 0 := by
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx,added]
    have he (t : ℝ) :
        (∫⁻ w, win A (insert (t,0,x) (G.events w)) (t,0,x) ∂G.sample) =
        G.sample {w | G.M w ≤ x} := by
      refine Eq.trans ?_ (flag_mass (measurableSet_le G.measurable_M measurable_const))
      apply lintegral_congr_ae
      filter_upwards [amounts_bounded h] with w hw
      have hh : BddAbove (insert (0:ℝ) (amount '' G.events w)) := by
        refine ⟨B,?_⟩
        rintro _ (rfl|⟨a,ha,rfl⟩)
        · exact h.1
        · exact hw _ ha
      have hm : maximum (insert (t,0,x) (G.events w)) = max x (G.M w) := by
        rw [maximum,image_insert_eq,insert_comm,csSup_insert hh (insert_nonempty _ _)]
        rfl
      simp only [win,hm,amount,hx,and_true,eq_comm (a:=x),max_eq_left_iff]
    simp_rw [he]
    simp
  · simp [added,win,flag,amount,hx]

theorem added_tie (h : G.bounded B) (x : ℝ) :
    added G tie x = G.sample {w | G.M w = x} := by
  have he (t : ℝ) :
      (∫⁻ w, tie (insert (t,0,x) (G.events w)) (t,0,x) ∂G.sample) =
      G.sample {w | G.M w = x} := by
    refine Eq.trans ?_ (flag_mass (measurableSet_eq_fun G.measurable_M measurable_const))
    apply lintegral_congr_ae
    filter_upwards [fresh h (t,0,x)] with w hw
    have ha : insert (t,0,x) (G.events w) \ {(t,0,x)} = G.events w := by
      ext a
      by_cases he : a = (t,0,x) <;> simp [he,hw.1]
    simp only [tie,rival,ha,M,amount]
  unfold added
  simp_rw [he]
  simp

end Sharp.PS.Cal
