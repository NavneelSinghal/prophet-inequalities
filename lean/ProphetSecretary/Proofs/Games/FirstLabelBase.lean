module

public import ProphetSecretary.Proofs.Games.FirstWaitBase
public import ProphetSecretary.Proofs.Games.FirstReachLaw
public import ProphetSecretary.Proofs.Games.Truncate

/-! The contribution of a single label in ps/cap.tex. Sample all its
competitors first and insert a fresh clock and mark for this label. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.First
open Game

variable {G : Game} {B : ℝ} {i : ℕ}

private theorem insert_label_map (h : G.bounded B) (hi : i ∈ G.active) :
    MeasurePreserving (fun z => refresh i z.1 z.2)
      ((uniform.prod (G.law i)).prod (G.without (i+1)).sample) G.sample := by
  have := clocks_prob h
  have := batches_prob h
  have := sample_prob h
  have := sample_prob (bounded_without h (i+1))
  have := (h.2.2.1 i hi).1.1
  let R := G.without (i+1)
  let erase (j : ℕ) (v : ℝ × ℝ) := if j = i then (v.1,0) else v
  have herase (j : ℕ) : MeasurePreserving (erase j) (G.clocks j) (R.clocks j) := by
    by_cases hj : j = i
    · subst j
      simp only [erase,clocks,R,without,hi,mem_ofPred_eq,ne_eq,not_true_eq_false,
        and_false,ite_false,ite_true]
      have h0 : MeasurePreserving (fun _ : ℝ => (0:ℝ)) (G.law i) (Measure.dirac 0) :=
        ⟨measurable_const, by rw [Measure.map_const,measure_univ,one_smul]⟩
      exact (MeasurePreserving.id uniform).prod h0
    · simp [R,clocks,without,erase,hj]
      exact MeasurePreserving.id _
  let E := fun w : Sample => ((fun j => erase j (w.1 j)),w.2)
  have he : MeasurePreserving E G.sample R.sample :=
    (Cut.mapFamily herase).prod (MeasurePreserving.id (Measure.infinitePi G.batches))
  have hp := (MeasurePreserving.id (uniform.prod (G.law i))).prod he
  let F (z : (ℝ × ℝ) × Sample) := refresh i z.1 z.2
  have hm := refresh_map h i
  rw [show G.clocks i = uniform.prod (G.law i) by simp [clocks,hi]] at hm
  have hid : F ∘ Prod.map id E = F := by
    funext z
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases hj : j = i <;> simp [F,refresh,E,erase,hj]
  refine ⟨hm.measurable,?_⟩
  change ((uniform.prod (G.law i)).prod R.sample).map F = _
  rw [← hp.map_eq, Measure.map_map hm.measurable hp.measurable]
  change ((uniform.prod (G.law i)).prod G.sample).map (F ∘ Prod.map id E) = _
  rw [hid]
  exact hm.map_eq

private theorem refresh_events (hi : i ∈ G.active) (p : ℝ × ℝ) (w : Sample) :
    G.events (refresh i p w) =
      insert (p.1,i+1,p.2) ((G.without (i+1)).events w) := by
  ext e
  constructor
  · rintro (⟨j,hj,rfl⟩|⟨q,hq,rfl⟩)
    · by_cases hji : j = i
      · subst j; exact Or.inl (by simp [refresh])
      · exact Or.inr (.inl ⟨j,⟨hj,by omega⟩,by simp [refresh,hji]⟩)
    · exact Or.inr (.inr ⟨q,hq,rfl⟩)
  · rintro (rfl | (⟨j,⟨hj,hji⟩,rfl⟩|⟨q,hq,rfl⟩))
    · exact Or.inl ⟨i,hi,by simp [refresh]⟩
    · have hne : j ≠ i := by omega
      exact Or.inl ⟨j,hj,by simp [refresh,hne]⟩
    · exact Or.inr ⟨q,hq,rfl⟩

private def excess (G : Game) (i : ℕ) (d : ℝ) (w : Sample) : ℝ :=
  if source (G.play firstPositive (0,w)) = i+1 then amount (G.play firstPositive (0,w))-d else 0

private theorem excess_refresh (hi : i ∈ G.active) (d : ℝ) (p : ℝ × ℝ) (w : Sample)
    (hf : {e ∈ G.events (refresh i p w) | 0 < amount e}.Finite)
    (ht : (G.events (refresh i p w)).InjOn Prod.fst) :
    excess G i d (refresh i p w) =
      (reach (G.without (i+1)) p.1).indicator
        (fun _ => (Ioi 0).indicator (fun x => x-d) p.2) w := by
  let z := ((0:ℝ),refresh i p w)
  let e : Event := (p.1,i+1,p.2)
  have he : G.events z.2 = insert e ((G.without (i+1)).events w) := refresh_events hi p w
  have iff_win : G.play firstPositive z = e ↔
      0 < p.2 ∧ w ∈ reach (G.without (i+1)) p.1 := by
    constructor
    · intro h
      rcases play_cases G z hf ht with ⟨_,hx⟩|hx
      · rw [h] at hx
        simp [e,expiry] at hx
      rw [h] at hx
      exact ⟨hx.1.2,fun b hb hp => hx.2 b ⟨he.symm ▸ (mem_insert_of_mem e hb),hp⟩⟩
    · rintro ⟨hp,hr⟩
      refine play_eq G z ht (he.symm ▸ mem_insert _ _) hp ?_
      intro b hb hbp
      rw [he] at hb
      rcases hb with rfl|hb
      · exact le_rfl
      · exact hr b hb hbp
  have iff_source : source (G.play firstPositive z) = i+1 ↔ G.play firstPositive z = e := by
    refine ⟨fun hs => ?_,fun h => by rw [h]; rfl⟩
    rcases G.play_mem_or_expiry firstPositive z with hx|hx
    · rw [he] at hx
      rcases hx with hx | (⟨j,⟨_,hji⟩,hj⟩|⟨q,_,hq⟩)
      · exact hx
      · rw [← hj] at hs
        exact (hji hs).elim
      · rw [← hq] at hs
        simp [source] at hs
    · simp [hx,source,expiry] at hs
  unfold excess
  change (if source (G.play firstPositive z) = i+1 then amount (G.play firstPositive z)-d else 0) = _
  by_cases hw : G.play firstPositive z = e
  · obtain ⟨hp,hr⟩ := iff_win.mp hw
    rw [ite_eq_left (iff_source.mpr hw),hw,indicator_of_mem hr,indicator_of_mem (show p.2 ∈ Ioi 0 from hp)]
    rfl
  · rw [ite_eq_right (mt iff_source.mp hw)]
    by_cases hr : w ∈ reach (G.without (i+1)) p.1
    · rw [indicator_of_mem hr,indicator_of_notMem (show p.2 ∉ Ioi 0 from
        fun hp => hw (iff_win.mpr ⟨hp,hr⟩))]
    · rw [indicator_of_notMem hr]

private theorem measurable_excess (h : G.bounded B) (hf : G.finiteCount) (i : ℕ) (d : ℝ) :
    Measurable (excess G i d) := by
  have hp : Measurable (fun w : Sample => G.play firstPositive (0,w)) :=
    (legal_firstPositive h hf).1.comp (measurable_const.prodMk measurable_id)
  exact Measurable.ite (measurableSet_eq_fun hp.snd.fst measurable_const)
    (hp.snd.snd.sub_const _) measurable_const

private theorem integrable_excess (h : G.bounded B) (hf : G.finiteCount) (i : ℕ) (d : ℝ) :
    Integrable (excess G i d) G.sample := by
  have := sample_prob h
  have hl : ∀ᵐ w ∂G.sample, ∀ e ∈ G.events w, 0 ≤ amount e :=
    amounts_ae h (p := fun x => 0 ≤ x) le_rfl (fun j hj => (h.2.2.1 j hj).1.2.1)
      (h.2.2.2.1.mono fun _ hx => hx.1)
  refine Integrable.of_bound (measurable_excess h hf i d).aestronglyMeasurable (B + ‖d‖) ?_
  filter_upwards [hl, amounts_bounded h] with w hl hu
  unfold excess
  split
  · apply (norm_sub_le _ _).trans
    apply add_le_add_left
    rcases G.play_mem_or_expiry firstPositive (0,w) with he|he
    · rw [Real.norm_eq_abs,abs_of_nonneg (hl _ he)]
      exact hu _ he
    · simpa [he,amount,expiry] using h.1
  · rw [norm_zero]
    exact add_nonneg h.1 (norm_nonneg _)

/-- Independence splits the payoff into a survival integral and a mark integral. -/
theorem label_factor (h : G.bounded B) (hf : G.finiteCount) (hi : i ∈ G.active) (d : ℝ) :
    (∫ z, if source (G.play firstPositive z) = i+1 then
        amount (G.play firstPositive z)-d else 0 ∂uniform.prod G.sample) =
      (∫ t, (G.without (i+1)).sample.real (reach (G.without (i+1)) t) ∂uniform) *
        ∫ x in Ioi 0, x-d ∂G.law i := by
  have := sample_prob h
  have := sample_prob (bounded_without h (i+1))
  have := (h.2.2.1 i hi).1.1
  have hm := measurable_excess h hf i d
  have hp := insert_label_map h hi
  change (∫ z, excess G i d z.2 ∂uniform.prod G.sample) = _
  rw [integral_pull measurePreserving_snd hm, ← integral_pull hp hm,
    integral_prod (fun z => excess G i d (refresh i z.1 z.2)) (hp.integrable_comp_of_integrable (integrable_excess h hf i d)),
    ← integral_indicator measurableSet_Ioi, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae
    (finite_above h le_rfl hf)), Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae
    (times_distinct h))] with p hf ht
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator (reach_meas _ _)]
  apply integral_congr_ae
  filter_upwards [hf,ht] with w hf ht
  exact excess_refresh hi d p w hf ht

end Sharp.PS.First
