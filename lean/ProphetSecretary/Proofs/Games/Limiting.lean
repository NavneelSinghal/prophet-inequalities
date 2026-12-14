module

public import ProphetSecretary.Proofs.Games.Rate
public import ProphetSecretary.Proofs.Games.Attainment
public import ProphetSecretary.Proofs.Games.Play
import Mathlib.Tactic.Linarith

/-! Removing labels with zero probability of a positive offer. A restricted
game policy lifts by discarding their arrivals. No decisions on the
remaining arrivals are changed, even on exceptional samples. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical ENNReal Sharp.Cloud

namespace Sharp.PS

variable {E : Normal}

theorem finite_stream (h : E.valid) : positiveMarks E.G.ν E.G.V := by
  have he := h.1.1.2.2
  have hν : ∀ᵐ x ∂E.G.ν, x ∈ Ioc 0 E.G.V := by
    have hz : ∀ᵐ x ∂E.G.ν, x ≠ 0 := by simpa [ae_iff] using he
    filter_upwards [h.2.2.2.1.2.2.2.1,hz] with x hx hx'
    exact ⟨lt_of_le_of_ne hx.1 hx'.symm,hx.2⟩
  have eq : E.G.ν univ = E.G.ν (Ioi 0) := by
    apply measure_congr
    filter_upwards [hν] with x hx
    exact ⟨fun _ => hx.1,fun _ => trivial⟩
  exact ⟨eq ▸ (Game.stream_le_intensity E.G _).trans_lt h.2.2.1,hν⟩

theorem rate_of_no_labels (h : E.valid) (hl : ∀ i ∈ E.ordinary.active, E.pᵢ i = 0) :
    E.rate = E.G.ν.real univ := by
  have : IsFiniteMeasure E.G.ν := ⟨(finite_stream h).1⟩
  have ht : (∏' i : E.ordinary.active, (1 - E.pᵢ i)) = 1 := by
    have he (i : E.ordinary.active) : 1 - E.pᵢ i = 1 := by rw [hl _ i.property,sub_zero]
    simp_rw [he,tprod_one]
  rw [Normal.rate,Normal.q_eq h.2.2.2.1,ht,one_mul,Real.log_exp,neg_neg]
  apply measureReal_congr
  filter_upwards [(finite_stream h).2] with x hx
  exact ⟨fun _ => trivial,fun _ => hx.1⟩

theorem null_label (h : E.valid) (hl : ∀ i ∈ E.ordinary.active, E.pᵢ i = 0)
    (i : ℕ) (hi : i ∈ E.ordinary.active) : E.G.law i = Measure.dirac 0 := by
  have ho := (h.2.2.2.1.2.2.1 i hi.1).1
  have := ho.1
  have hz : ∀ᵐ x ∂E.G.law i, x ≤ 0 := by
    rw [ae_iff]
    simpa [not_le,Ioi] using (measureReal_eq_zero_iff (measure_ne_top (E.G.law i)
      (Ioi 0))).mp (hl i hi)
  have he : id =ᵐ[E.G.law i] fun _ => (0:ℝ) := by
    filter_upwards [ho.2.1,hz] with x hp hn
    exact le_antisymm hn hp
  simpa [Measure.map_const] using Measure.map_congr he

theorem restricted_sample (h : E.valid) (hd : E.constant)
    (hl : ∀ i ∈ E.ordinary.active, E.pᵢ i = 0) :
    (restricted E.d E.G.ν 1).sample = E.G.sample := by
  have hc : (restricted E.d E.G.ν 1).clocks = E.G.clocks := by
    funext i
    by_cases hi : i = 0
    · subst i
      have ha : 0 ∈ E.G.active := h.2.2.2.2.2.2.2.1
      change E.G.law 0 = Measure.dirac E.d at hd
      simp [Game.clocks, restricted, ha,hd]
    · by_cases hm : i ∈ E.G.active
      · have ho : i ∈ E.ordinary.active := ⟨hm,by omega⟩
        simp [Game.clocks,restricted,hi,hm,null_label h hl i ho]
      · simp [Game.clocks,restricted,hi,hm]
  change (Measure.infinitePi (restricted E.d E.G.ν 1).clocks).prod
      (Measure.infinitePi E.G.batches) = _
  rw [hc]
  rfl


def keepPrincipal (r : Policy) : Policy :=
  fun u S e => source e ≤ 1 ∧ r u {b ∈ S | source b ≤ 1} e

theorem restricted_events (h : E.valid) (ω : Sample) :
    (restricted E.d E.G.ν 1).events ω = {e ∈ E.G.events ω | source e ≤ 1} := by
  ext e
  have ha : 0 ∈ E.G.active := h.2.2.2.2.2.2.2.1
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨p,hp,rfl⟩)
    · have hzero : i = 0 := hi
      subst i
      exact ⟨Or.inl ⟨0,ha,rfl⟩,le_rfl⟩
    · exact ⟨Or.inr ⟨p,hp,rfl⟩,zero_le_one⟩
  · rintro ⟨⟨i,hi,rfl⟩|⟨p,hp,rfl⟩,hsource⟩
    · change i+1 ≤ 1 at hsource
      have he : i = 0 := by omega
      exact Or.inl ⟨i,he,rfl⟩
    · exact Or.inr ⟨p,hp,rfl⟩

theorem restricted_candidates (h : E.valid) (r : Policy) (z : ℝ × Sample) :
    E.G.candidates (keepPrincipal r) z = (restricted E.d E.G.ν 1).candidates r z := by
  unfold Game.candidates eligible keepPrincipal
  rw [restricted_events h]
  have he (e : Event) : {b ∈ {b ∈ E.G.events z.2 | b.1 < e.1} | source b ≤ 1} =
      {b ∈ {b ∈ E.G.events z.2 | source b ≤ 1} | b.1 < e.1} := by
    ext b
    simp [and_left_comm,and_comm]
  simp_rw [he]
  ext e
  simp only [mem_ofPred_eq,and_assoc]

theorem restricted_value_le (h : E.valid) (hd : E.constant)
    (hl : ∀ i ∈ E.ordinary.active, E.pᵢ i = 0) :
    (restricted E.d E.G.ν 1).V ≤ E.G.V := by
  let R := restricted E.d E.G.ν 1
  have hs : R.sample = E.G.sample := restricted_sample h hd hl
  refine csSup_le ⟨_,Game.wait,R.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  have hleg : E.G.Legal (keepPrincipal r) := by
    apply Game.legal_of_decisions
    · intro e he
      simp_rw [restricted_candidates h]
      exact hr.2.1 e he
    · rw [← hs]
      simp_rw [restricted_candidates h]
      exact hr.2.2
  have hp (z : ℝ × Sample) : E.G.play (keepPrincipal r) z = R.play r z :=
    congrArg first (restricted_candidates h r z)
  have he : R.value r = E.G.value (keepPrincipal r) := by
    unfold Game.value
    rw [hs]
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    simp [hp,R,restricted,Game.score,h.2.1,h.1.1.2.1]
  exact he.le.trans (Game.value_le_V h.2.2.2.1 hleg)



theorem restricted_P (h : E.valid) (hd : E.constant)
    (hl : ∀ i ∈ E.ordinary.active, E.pᵢ i = 0) :
    (restricted E.d E.G.ν 1).P = E.G.P := by
  let R := restricted E.d E.G.ν 1
  have hb : E.G.bounded E.G.V := h.2.2.2.1
  have ha : ∀ᵐ ω ∂E.G.sample, ∀ i ∈ E.ordinary.active, (ω.1 i).2 = 0 := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : i ∈ E.ordinary.active
    · have h0 : ∀ᵐ x ∂E.G.law i, x = 0 := by rw [null_label h hl i hi]; simp
      exact ((Game.mark_marginal hb i hi.1).quasiMeasurePreserving.ae h0).mono
        fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h' => (hi h').elim
  unfold Game.P
  rw [h.2.1, restricted_sample h hd hl]
  congr 1
  apply integral_congr_ae
  filter_upwards [ha,Game.amounts_bounded hb] with ω hw hω
  have he : R.events ω = {e ∈ E.G.events ω | source e ≤ 1} := restricted_events h ω
  have hm (F : Game) (hs : F.events ω ⊆ E.G.events ω)
      (e : Event) (he : e ∈ F.events ω) : amount e ≤ F.M ω := by
    have hu : BddAbove (insert (0:ℝ) (amount '' F.events ω)) := by
      refine ⟨E.G.V,?_⟩
      rintro x (rfl | ⟨a,ha,rfl⟩)
      · exact hb.1
      · exact hω a (hs ha)
    exact le_csSup hu (Or.inr ⟨_,he,rfl⟩)
  have hs : R.events ω ⊆ E.G.events ω := he ▸ fun _ h' => h'.1
  change R.M ω = E.G.M ω
  apply le_antisymm
  · exact Game.M_le_of_forall (E.G.M_nonneg ω) (fun e h' => hm E.G Subset.rfl e (hs h'))
  · apply Game.M_le_of_forall (R.M_nonneg ω)
    intro e h'
    by_cases hsrc : source e ≤ 1
    · exact hm R hs e (by rw [he]; exact ⟨h',hsrc⟩)
    · rcases h' with ⟨i,hi,rfl⟩|⟨p,hp,rfl⟩
      · have ho : i ∈ E.ordinary.active := ⟨hi,fun hh => hsrc (le_of_eq hh)⟩
        exact (hw i ho).le.trans (R.M_nonneg ω)
      · exact (hsrc zero_le_one).elim

theorem limiting_of_no_labels (h : E.valid) (hd : E.constant)
    (hl : ∀ i ∈ E.ordinary.active, E.pᵢ i = 0)
    (hr : E.rate ∈ Ioo 0.04 0.65) (he : c = C)
    (hrule : ∀ d ≥ 0, ∀ (ν : Law) (J : ℝ), 0 ≤ J → ν univ < ⊤ →
      (∃ B, ∀ᵐ x ∂ν, x ∈ Icc 0 B) → C * (restricted d ν J).P ≤ (restricted d ν J).V) :
    limiting E.d E.G.ν := by
  have hν := finite_stream h
  have hpos : 0 < E.d := h.2.2.2.2.2.2.2.2.2.2.2.1
  rw [rate_of_no_labels h hl] at hr
  refine ⟨hpos,⟨_,hν⟩,hr,le_antisymm ?_ ?_⟩
  · rw [restricted_P h hd hl,← h.1.2.2]
    exact restricted_value_le h hd hl
  · rw [he]
    exact hrule _ hpos.le _ _ zero_le_one hν.1
      ⟨_,hν.2.mono fun _ hx => ⟨hx.1.le,hx.2⟩⟩


end Sharp.PS
