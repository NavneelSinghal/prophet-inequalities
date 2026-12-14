module

public import ProphetSecretary.Proofs.Games.CalInsert
public import ProphetSecretary.Proofs.Games.CalSum
public import ProphetSecretary.Proofs.Games.CalLabel
public import ProphetSecretary.Proofs.Games.CalClose

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cal
open Game
variable {G : Game} {B x : ℝ} {j : ℕ} {μ : Law}

theorem supported_stream (h : G.Extremal) : ∀ᵐ x ∂G.ν, 0 < x ∧ supports G.ν x := by
  obtain ⟨B,hb⟩ := h.1.1
  have hn : ∀ᵐ x ∂G.ν, x ≠ 0 := by rw [ae_iff]; simp [h.1.2.2]
  filter_upwards [support_ae G.ν,hb.2.2.2.1,hn] with x hs hx hne
  exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hne),hs⟩

theorem rivals_stream (G : Game) (w : Sample) : G.rivals 0 w = G.M w := by simp [rivals,M]

theorem no_atom_stream (h : G.bounded B) (hc : 0 < c) (hm : Match G 0)
    (hx : 0 < x) (hs : supports G.ν x) :
    G.sample {w | G.M w = x} = 0 := by
  have := sample_prob h
  have he := mul_left_cancel₀ hc.ne' ((hm x hx hs).1.symm.trans (hm x hx hs).2)
  simp only [prob,rivals_stream,measureReal_def] at he
  have ha := ENNReal.toReal_eq_toReal_iff' (measure_ne_top G.sample {w | G.M w < x}) (measure_ne_top G.sample {w | G.M w ≤ x})
  have he' : G.sample {w | G.M w < x} = G.sample {w | G.M w ≤ x} :=
    ha.mp he
  have hu : {w | G.M w ≤ x} = {w | G.M w < x} ∪ {w | G.M w = x} :=
    by ext w; simp [le_iff_lt_or_eq]
  have hd : Disjoint {w | G.M w < x} {w | G.M w = x} :=
    disjoint_left.mpr fun w hw he => (show G.M w < x from hw).ne he
  rw [hu,measure_union hd (measurableSet_eq_fun G.measurable_M measurable_const)] at he'
  exact (ENNReal.add_right_inj (measure_ne_top _ _)).mp (by rw [← he',add_zero])

theorem no_stream_tie (h : G.Extremal) (hc : 0 < c) (hm : Match G 0) :
    ∀ᵐ w ∂G.sample, ∀ e ∈ G.events w, source e = 0 →
      rival (G.events w) e ≠ amount e := by
  obtain ⟨B,hb⟩ := h.1.1
  have ht : total G tie = 0 := by
    rw [total_added hb (obs_tie G)]
    refine Eq.trans (lintegral_congr_ae (g:=fun _ => 0) ?_) (by simp)
    filter_upwards [supported_stream h] with x hx
    rw [added_tie hb,no_atom_stream hb hc hm hx.1 hx.2]
  have hz := (lintegral_eq_zero_iff (streamSum_meas (obs_tie G).full)).mp ht
  filter_upwards [hz] with w hw
  exact sum_zero (P:=fun e => rival (G.events w) e = amount e) hw

theorem lesser {w : Sample} (h : ∀ e ∈ G.events w, amount e ≤ B) (hb : 0 ≤ B)
    {E : Set Event} (he : E ⊆ G.events w) {e : Event} (ha : e ∈ E) :
    amount e ≤ maximum E ∧ maximum E ≤ G.M w := by
  have hu : BddAbove (insert (0:ℝ) (amount '' G.events w)) := by
    refine ⟨B,?_⟩
    rintro _ (rfl|⟨a,ha,rfl⟩)
    · exact hb
    · exact h _ ha
  have hh : insert (0:ℝ) (amount '' E) ⊆ insert (0:ℝ) (amount '' G.events w) :=
    insert_subset_insert (image_mono he)
  exact ⟨le_csSup (hu.mono hh) (Or.inr ⟨e,ha,rfl⟩),
    csSup_le_csSup hu (insert_nonempty _ _) hh⟩


theorem unique (h : Optimal G) (hc : 0 < c) : G.uniqueWinner := by
  obtain ⟨B,hb⟩ := h.1.1.1
  have hp := maximum_pos h hc
  have hs := no_stream_tie h.1 hc (match_of_optimal h hc (mem_insert _ _))
  have hl := ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi =>
    (label_selected h.1 hc hp i hi (match_of_optimal h hc (Or.inr ⟨i,hi,rfl⟩))).2
  filter_upwards [hp,hs,hl,amounts_bounded hb,maximum_attained hb] with w hw hn hf hu ha
  obtain ⟨e,he,hm⟩ := ha hw
  refine ⟨hw,e,⟨he,hm⟩,?_⟩
  rintro a ⟨ha',ha⟩
  by_contra hne
  rcases he with ⟨i,hi,rfl⟩|⟨p,hp',rfl⟩
  · have hh : source a ≠ i+1 := fun hs' => hne (Label.label_eq ha' hs')
    have hh' := lesser hu hb.1 (E:={b ∈ G.events w | i+1 = 0 ∨ source b ≠ i+1})
      (fun _ hx => hx.1) (show a ∈ _ from ⟨ha',Or.inr hh⟩)
    exact (hf i hi hm).not_ge (le_trans (le_of_eq (hm.trans ha.symm)) hh'.1)
  · let e := (p.1,0,p.2)
    have he : e ∈ G.events w := Or.inr ⟨p,hp',rfl⟩
    have hh := lesser hu hb.1 (E:=G.events w \ {e}) sdiff_subset
      (show a ∈ _ from ⟨ha',hne⟩)
    exact hn e he rfl (le_antisymm (hh.2.trans_eq hm.symm)
      (le_trans (le_of_eq (hm.trans ha.symm)) hh.1))


variable {A : Set ℝ}

theorem win_prob (h : G.bounded B) (hw : G.uniqueWinner) (ha : MeasurableSet A) :
    total G (win A) = ENNReal.ofReal (G.won 0 A) := by
  have := sample_prob h
  rw [won,prob,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine Eq.trans ?_ (flag_mass (Moment.winning_measurable G 0 ha))
  apply lintegral_congr_ae
  filter_upwards [hw,sum_hit h] with w hw' hs
  have he := hs (fun a => amount a = G.M w ∧ amount a ∈ A)
    (fun _ hx _ hy ha hb => hw'.2.unique ⟨hx,ha.1⟩ ⟨hy,hb.1⟩)
  refine he.trans ?_
  simp only [flag,and_left_comm]

theorem sel_prob (h : G.bounded B) (hb : G.bonus = 0) (hj : 0 < G.J)
    (ha : MeasurableSet A) : total G (sel G A) = ENNReal.ofReal (G.selected 0 A) := by
  have := sample_prob h
  have hm : Measurable G.picked :=
    (Cut.legal_opt h hb hj).1.comp (measurable_const.prodMk measurable_id)
  have he : MeasurableSet {w | G.picked w ≠ expiry ∧ source (G.picked w) = 0 ∧
        amount (G.picked w) ∈ A} := (measurableSet_eq_fun hm measurable_const).compl.inter
    ((measurableSet_eq_fun hm.snd.fst measurable_const).inter (hm.snd.snd ha))
  rw [selected,prob,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine Eq.trans ?_ (flag_mass he)
  apply lintegral_congr_ae
  filter_upwards [sum_hit h,times_ae h] with w hs ht
  have hw := hs (fun a => G.picked w = a ∧ amount a ∈ A)
    (fun _ _ _ _ ha hb => ha.1.symm.trans hb.1)
  have ha' : (∃ e ∈ G.events w, source e = 0 ∧ G.picked w = e ∧ amount e ∈ A) ↔
      G.picked w ≠ expiry ∧ source (G.picked w) = 0 ∧ amount (G.picked w) ∈ A := by
    constructor
    · rintro ⟨_,hx,hs',rfl,hy⟩
      refine ⟨fun he => ?_,hs',hy⟩
      have hh := (ht _ hx).2
      rw [he] at hh
      norm_num [expiry] at hh
    · rintro ⟨hx,hs',hy⟩
      exact ⟨_,(G.play_mem_or_expiry G.optimal (0,w)).resolve_right hx,hs',rfl,hy⟩
  refine hw.trans ?_
  simp only [flag,ha']
  split_ifs <;> rfl


theorem stream_selected (h : G.Extremal) (hc : 0 < c) (hw : G.uniqueWinner)
    (hm : Match G 0) (ha : MeasurableSet A) : G.selected 0 A = c * G.won 0 A := by
  obtain ⟨B,hb⟩ := h.1.1
  have := sample_prob hb
  have he : total G (sel G A) = ENNReal.ofReal c * total G (win A) := by
    rw [total_added hb (obs_sel hb h.1.2.1 h.2.1 ha),total_added hb (obs_win G ha),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [supported_stream h] with x hx
    rw [added_sel hb h.1.2.1,added_win hb,(hm x hx.1 hx.2).2]
    simp only [prob,rivals_stream,measureReal_def,ENNReal.ofReal_mul hc.le,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    split <;> simp
  rw [sel_prob hb h.1.2.1 h.2.1 ha,win_prob hb hw ha] at he
  have hr := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal (show 0 ≤ G.selected 0 A from measureReal_nonneg),
    ENNReal.toReal_ofReal (show 0 ≤ G.won 0 A from measureReal_nonneg)] using hr

theorem calibration (h : Optimal G) (hc : 0 < c) : G.calibrated := by
  have hm (j : ℕ) (hj : j ∈ G.indices) := match_of_optimal h hc hj
  have hw := unique h hc
  have hs : ∀ j ∈ G.indices, ∀ A, MeasurableSet A → G.selected j A = c * G.won j A := by
    rintro j (rfl|⟨i,hi,rfl⟩) A ha
    · exact stream_selected h.1 hc hw (hm _ (mem_insert _ _)) ha
    · exact (label_selected h.1 hc (maximum_pos h hc) i hi (hm _ (Or.inr ⟨_,hi,rfl⟩))).1 A ha
  exact ⟨fun _ hi => label_min h hi,fun _ hx => ⟨stream_nonneg h hx,stream_min h⟩,
    hm,hw,hs,close h.1 hw hs⟩

end Sharp.PS.Cal
