module

public import ProphetSecretary.Proofs.Games.CalLabelLaw
public import ProphetSecretary.Proofs.Games.LocalFiniteness
public import ProphetSecretary.Proofs.Games.ProphetLabel
import Mathlib.Tactic.Linarith

/-! Probabilities of a strict win close to the ordinary lower endpoint. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Contact
open Game

variable {E : Normal} {j : ℕ} {x : ℝ}

theorem lower (h : E.valid) (hj : j ∈ E.ordinary.indices) (hx : 0 < x)
    (hs : supports (E.G.marks j) x) : E.a ≤ x := by
  rw [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  exact csInf_le ⟨0,fun _ hy => hy.1.le⟩ ⟨hx,j,hj,hs⟩

theorem index (hj : j ∈ E.ordinary.indices) : j ∈ E.G.indices ∧ 1 ≠ j := by
  rcases hj with rfl|⟨k,hk,rfl⟩
  · exact ⟨Or.inl rfl,one_ne_zero⟩
  exact ⟨Or.inr ⟨k,hk.1,rfl⟩,Ne.symm hk.2⟩

theorem rivals_eq (G : Game) (j : ℕ) : G.rivals j = (G.without j).M := by
  cases j with
  | zero =>
    rw [show G.without 0 = G by simp [without]]
    funext w
    simp [rivals,M]
  | succ k => exact funext (Prophet.rivals_eq G k)

theorem sub_events (G : Game) (j : ℕ) (w : Sample) :
    (G.without j).events w ⊆ G.events w := by
  rintro e (⟨i,hi,rfl⟩|⟨p,hp,rfl⟩)
  · exact Or.inl ⟨i,hi.1,rfl⟩
  · exact Or.inr ⟨p,hp,rfl⟩

theorem rivals_meas (G : Game) (j : ℕ) : Measurable (G.rivals j) :=
  rivals_eq G j ▸ (G.without j).measurable_M

theorem rivals_le (h : E.valid) (hj : j ∈ E.ordinary.indices) :
    ∀ᵐ w ∂E.G.sample, E.d ≤ E.G.rivals j w := by
  obtain ⟨_,_,_,hb,_,_,_,hi,_,_,_,_,ha,_,_,hl,_⟩ := h
  filter_upwards [amounts_bounded hb,(mark_marginal hb 0 hi).quasiMeasurePreserving.ae hl]
    with w hw hd
  rw [rivals_eq]
  have he : ((w.1 0).1,1,(w.1 0).2) ∈ (E.G.without j).events w :=
    Or.inl ⟨0,⟨hi,(index hj).2⟩,rfl⟩
  exact le_trans (show E.d ≤ (w.1 0).2 by
    rcases hd with hd|hd
    · exact hd.ge
    · exact ha.le.trans hd.1.le) (Cut.mem_event_le
      (fun e he => hw e (sub_events _ _ _ he)) hb.1 he)

theorem q_le (h : E.valid) (j : ℕ) : E.q ≤ E.qExcept j := by
  have hb : E.ordinary.bounded E.G.V := bounded_without h.2.2.2.1 1
  have := sample_prob hb
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [amounts_bounded hb] with w hw he
  change E.ordinary.M w = 0 at he
  rw [rivals_eq]
  exact le_antisymm (M_le_of_forall le_rfl fun e ht =>
    (Cut.mem_event_le hw hb.1 (sub_events _ _ _ ht)).trans_eq he) (M_nonneg _ _)

private theorem ordinary_zero (h : E.valid) (j : ℕ) :
    prob E.G.sample (fun w => E.ordinary.rivals j w ≤ E.d) = E.qExcept j := by
  have hb : E.ordinary.bounded E.G.V := bounded_without h.2.2.2.1 1
  have hd : 0 < E.d := h.2.2.2.2.2.2.2.2.2.2.2.1
  have ha : E.d < E.a := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have mp : MeasurePreserving (Pending.project E.ordinary.active) E.G.sample E.ordinary.sample :=
    Pending.project_map h.2.2.2.1 (fun _ hi => hi.1)
  have he (w : Sample) : E.ordinary.rivals j (Pending.project E.ordinary.active w) =
      E.ordinary.rivals j w := by
    rw [rivals_eq,M,M]
    let S := (E.ordinary.without j).active
    have hl : (fun i => (((Pending.project E.ordinary.active w).1 i).1,i+1,
        ((Pending.project E.ordinary.active w).1 i).2)) '' S =
        (fun i => ((w.1 i).1,i+1,(w.1 i).2)) '' S :=
      image_congr fun i hi => by simp [Pending.project,Pending.mark,show i ∈ E.ordinary.active from hi.1]
    unfold events
    rw [hl]
    rfl
  have hm : MeasurableSet {w | E.ordinary.rivals j w ≤ E.d} :=
    measurableSet_le (rivals_meas _ _) measurable_const
  have he' : ∀ᵐ w ∂E.ordinary.sample, ∀ e ∈ E.ordinary.events w, 0 < amount e → E.a ≤ amount e := by
    refine amounts_ae (p := fun x => 0 < x → E.a ≤ x) hb (fun he => (lt_irrefl _ he).elim) ?_ ?_
    · intro k hk
      exact (Cal.support_ae (E.G.law k)).mono fun x hx hp =>
        lower h (Or.inr ⟨k,hk,rfl⟩) hp hx
    · exact (Cal.support_ae E.G.ν).mono fun x hx hp => lower h (Or.inl rfl) hp hx
  unfold Normal.qExcept prob
  have hr := mp.measure_preimage hm.nullMeasurableSet
  simp only [preimage,mem_ofPred_eq,he] at hr
  rw [measureReal_def,measureReal_def,hr]
  congr 1
  apply measure_congr
  filter_upwards [he',amounts_bounded hb] with w hw hu
  simp only [rivals_eq]
  refine ⟨fun ht => le_antisymm (M_le_of_forall le_rfl ?_) (M_nonneg _ _),fun ht => ht.le.trans hd.le⟩
  exact fun e he => le_of_not_gt fun hp => ha.not_ge
    ((hw e (sub_events _ _ _ he) hp).trans ((Cut.mem_event_le
      (fun u hv => hu u (sub_events _ _ _ hv)) hb.1 he).trans ht))

theorem factor (h : E.valid) (hj : j ∈ E.ordinary.indices) :
    prob E.G.sample (fun w => E.G.rivals j w ≤ E.d) = E.p * E.qExcept j := by
  have hz := ordinary_zero h j
  obtain ⟨_,_,_,hb,_,_,_,hi,_,_,_,_,ha,_,_,hl,_⟩ := h
  have := sample_prob hb
  have := (hb.2.2.1 0 hi).1.1
  have he : (E.G.law 0).real (Iic E.d) = E.p := by
    apply measureReal_congr
    filter_upwards [hl] with x hx
    rcases hx with rfl|hx
    · simp
    · simp [(ha.trans hx.1).not_ge,(ha.trans hx.1).ne']
  have mp := Cal.Label.put_map hb hi
  let D := E.G.without j
  have hi' : 0 ∈ D.active := ⟨hi,(index hj).2⟩
  have hm : MeasurableSet {w | D.M w ≤ E.d} := measurableSet_le D.measurable_M measurable_const
  have hd : D.without 1 = E.ordinary.without j := by
    have hs : {i ∈ D.active | i+1 ≠ 1} = {i ∈ E.ordinary.active | i+1 ≠ j} := by
      ext i
      simp only [D,Normal.ordinary,without,mem_ofPred_eq,and_assoc,and_comm,and_left_comm]
    unfold without
    rw [hs]
    rfl
  have hm' : Cal.Label.put 0 ⁻¹' {w | D.M w ≤ E.d} =ᵐ[((E.G.law 0).prod uniform).prod E.G.sample]
      (Iic E.d ×ˢ univ) ×ˢ {w | D.rivals 1 w ≤ E.d} := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (amounts_bounded hb)] with z hu
    have hx := (Cal.Label.fresh_max hi' z.1.1 z.1.2 z.2
      (fun e he => hu e (sub_events _ _ _ he)) hb.1).1
    simp only [mem_preimage,mem_ofPred_eq,Cal.Label.put,hx,max_le_iff,
      mem_prod,mem_Iic,mem_univ,and_true]
  rw [rivals_eq,← he,← hz,prob,measureReal_def,← mp.measure_preimage hm.nullMeasurableSet,
    measure_congr hm',Measure.prod_prod,Measure.prod_prod,measure_univ,mul_one,ENNReal.toReal_mul,
    rivals_eq,hd,← rivals_eq]
  rfl

variable {J : ℕ → ℕ} {y : ℕ → ℝ}

/-- The whole sample has only finitely many positive offers. Thus eventually
no rival can lie strictly between the small atom and a decreasing test mark.
At a fixed endpoint a strict win automatically excludes ties. -/
theorem clear (h : E.valid) (hy : Tendsto y atTop (𝓝 E.a))
    (hat : (∀ j ∈ E.ordinary.indices, E.G.marks j {E.a} = 0) ∨ ∀ n, y n = E.a) :
    ∀ᵐ w ∂E.G.sample, ∀ᶠ n in atTop, ∀ j, E.G.rivals j w < y n → E.G.rivals j w ≤ E.d := by
  have hd : 0 < E.d := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hl : ∀ j ∈ E.ordinary.indices, ∀ᵐ x ∂E.G.marks j,
      E.d < x → ∀ᶠ n in atTop, y n ≤ x := by
    intro j hj
    have hz : ∀ᵐ x ∂E.G.marks j, x = E.a → ∀ n, y n = E.a := by
      rcases hat with he|he
      · have : ∀ᵐ x ∂E.G.marks j, x ≠ E.a := by simpa [ae_iff] using he j hj
        exact this.mono fun _ hx h => (hx h).elim
      exact .of_forall fun _ _ => he
    filter_upwards [hz,Cal.support_ae _] with x hx hs hdx
    rcases (lower h hj (hd.trans hdx) hs).eq_or_lt with he|he
    · exact .of_forall fun n => ((hx he.symm n).trans he).le
    · exact (hy.eventually (gt_mem_nhds he)).mono fun _ ht => ht.le
  have hb := h.2.2.2.1
  have hu : ∀ᵐ w ∂E.G.sample, ∀ e ∈ E.G.events w, E.d < amount e →
      ∀ᶠ n in atTop, y n ≤ amount e := by
    refine amounts_ae (p := fun x => E.d < x → ∀ᶠ n in atTop, y n ≤ x)
      hb (fun he => (hd.not_gt he).elim) ?_ (hl 0 (Or.inl rfl))
    intro i hi
    by_cases hz : i = 0
    · subst i
      filter_upwards [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] with x hx hdx
      exact (hy.eventually (gt_mem_nhds (hx.resolve_left hdx.ne').1)).mono fun _ ht => ht.le
    exact hl (i+1) (Or.inr ⟨i,⟨hi,by omega⟩,rfl⟩)
  filter_upwards [hu,finite_above hb le_rfl h.2.2.1,amounts_bounded hb] with w hw hf hb'
  have he : ∀ᶠ n in atTop, ∀ e ∈ {e ∈ E.G.events w | 0 < amount e}, E.d < amount e → y n ≤ amount e := by
    refine hf.eventually_all.mpr fun e he => ?_
    by_cases hd' : E.d < amount e
    · exact (hw e he.1 hd').mono fun _ hy _ => hy
    exact .of_forall fun _ hx => (hd' hx).elim
  filter_upwards [he] with n hn j
  rw [rivals_eq]
  intro hx
  refine M_le_of_forall hd.le fun e ht => le_of_not_gt fun hde => hx.not_ge ?_
  exact (hn e ⟨sub_events _ _ _ ht,hd.trans hde⟩ hde).trans
    (Cut.mem_event_le (fun e he => hb' e (sub_events _ _ _ he)) hb.1 ht)

theorem wins (h : E.valid) (hj : ∀ n, J n ∈ E.ordinary.indices)
    (hy : ∀ n, E.d < y n)
    (hw : ∀ᵐ w ∂E.G.sample, ∀ᶠ n in atTop, ∀ j, E.G.rivals j w < y n → E.G.rivals j w ≤ E.d) :
    Tendsto (fun n => prob E.G.sample (fun w => E.G.rivals (J n) w < y n) -
      E.p * E.qExcept (J n)) atTop (𝓝 0) := by
  have := sample_prob h.2.2.2.1
  let S n := {w | E.G.rivals (J n) w < y n}
  let T n := {w | E.G.rivals (J n) w ≤ E.d}
  have hm (n : ℕ) : MeasurableSet (T n) := measurableSet_le (rivals_meas _ _) measurable_const
  have hs (n : ℕ) : MeasurableSet (S n \ T n) :=
    (measurableSet_lt (rivals_meas _ _) measurable_const).diff (hm n)
  let f (n : ℕ) := (S n \ T n).indicator (fun _ => (1:ℝ))
  have he (n : ℕ) : E.G.sample.real (S n) - E.p * E.qExcept (J n) =
      ∫ w, f n w ∂E.G.sample := by
    have ht : T n ⊆ S n := fun w hx => lt_of_le_of_lt hx (hy n)
    rw [← factor h (hj n),show prob E.G.sample (fun w => E.G.rivals (J n) w ≤ E.d) =
      E.G.sample.real (T n) from rfl,← measureReal_sdiff ht (hm n)]
    simp [f,integral_indicator (hs n)]
  change Tendsto (fun n => E.G.sample.real (S n) - E.p * E.qExcept (J n)) _ _
  simp_rw [he]
  have hf : ∀ᵐ w ∂E.G.sample, Tendsto (fun n => f n w) atTop (𝓝 0) := by
    filter_upwards [hw] with w hw'
    apply tendsto_const_nhds.congr'
    filter_upwards [hw'] with n hn
    exact (indicator_of_notMem (show w ∉ S n \ T n from fun hh => hh.2 (hn _ hh.1)) _).symm
  simpa using tendsto_integral_of_dominated_convergence (F := f) (f := fun _ => (0:ℝ))
    (fun _ => 1) (fun n => (measurable_const.indicator (hs n)).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun w => by simp [f,indicator]; split <;> simp) hf

end Sharp.PS.Contact
