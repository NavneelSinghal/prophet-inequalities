module

public import ProphetSecretary.Proofs.Games.RaiseData
public import ProphetSecretary.Proofs.Games.CalMecke
public import ProphetSecretary.Proofs.Games.ProphetLabel
public import ProphetSecretary.Proofs.Games.LocalFiniteness
public import ProphetSecretary.Proofs.Games.FirstReachLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! A positive rival maximum below the conditioning level must come from
one of the erased offers. Count each possible source, allowing ties. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Raise
open Game

variable {G : Game} {i : ℕ} {y : ℝ} {s : Set ℝ}


private theorem stream_hit (h : Setup G i y) (hs : MeasurableSet s) :
    G.sample {w | ∃ p ∈ stream w, p.2 ∈ s} ≤ G.ν s := by
  have := sample_prob h.bound
  have : IsFiniteMeasure G.ν := ⟨(First.stream_pos h.unit).1⟩
  let f (_ : Set Event) (e : Event) : ℝ≥0∞ := s.indicator 1 (amount e)
  have hm : Measurable (fun z : Sample × Event => f (G.events z.1) z.2) :=
    (measurable_const.indicator hs).comp measurable_snd.snd.snd
  have ht := mul_meas_ge_le_lintegral (μ:=G.sample) (Cal.streamSum_meas hm) 1
  rw [one_mul,Cal.mecke h.bound hm hm] at ht
  have he (p : ℝ × ℝ) :
      (∫⁻ w, f (insert (Cal.point p) (G.events w)) (Cal.point p) ∂G.sample) =
        (univ ×ˢ s).indicator (1 : (ℝ × ℝ) → ℝ≥0∞) p := by
    by_cases hp : p.2 ∈ s <;> simp [f,Cal.point,amount,hp]
  simp_rw [he] at ht
  rw [lintegral_indicator_one (MeasurableSet.univ.prod hs),Measure.prod_prod,
    measure_univ,one_mul] at ht
  refine le_trans (measure_mono ?_) ht
  rintro w ⟨p,hp,hs'⟩
  obtain ⟨k,l,hl,rfl⟩ := mem_iUnion.mp hp
  refine le_trans ?_ (le_tsum (fun k =>
    ∑ a ∈ Finset.range (w.2 k).1, f (G.events w) (Cal.point ((w.2 k).2 a))) k)
  refine le_trans ?_ (Finset.single_le_sum (f:=fun a =>
    f (G.events w) (Cal.point ((w.2 k).2 a))) (fun _ _ => zero_le) (Finset.mem_range.mpr hl))
  simp [f,Cal.point,amount,hs']

private def hit (G : Game) (i j : ℕ) (s : Set ℝ) :=
  {w | ∃ e ∈ G.events w, source e = j ∧ j ≠ i+1 ∧ amount e ∈ s}

private theorem hit_le (h : Setup G i y) (hs : MeasurableSet s)
    (j : ℕ) (hj : j ∈ G.indices) :
    G.sample (hit G i j (s ∩ Ioo 0 y)) ≤ G.erased i y j s := by
  by_cases hn : j = i+1
  · simp [hit,erased,hn]
  rw [erased,ite_eq_right hn,Measure.restrict_apply hs]
  cases j with
  | zero =>
    refine (measure_mono ?_).trans (stream_hit h (hs.inter measurableSet_Ioo))
    rintro w ⟨e,⟨k,_,rfl⟩|⟨p,hp,rfl⟩,he,_,ha⟩
    · exact (Nat.succ_ne_zero k he).elim
    · exact ⟨p,hp,ha⟩
  | succ k =>
    have hk : k ∈ G.active := by simpa [indices] using hj
    refine (measure_mono ?_).trans_eq ((mark_marginal h.bound k hk).measure_preimage
      (hs.inter measurableSet_Ioo).nullMeasurableSet)
    rintro w ⟨e,⟨l,_,rfl⟩|⟨p,_,rfl⟩,he,_,ha⟩
    · obtain rfl := Nat.succ.inj (show l+1 = k+1 from he)
      exact ha
    · exact (Nat.succ_ne_zero k he.symm).elim

private theorem rival_hit (h : Setup G i y) :
    ∀ᵐ w ∂G.sample, 0 < G.rivals (i+1) w →
      ∃ e ∈ G.events w, source e ≠ i+1 ∧ amount e = G.rivals (i+1) w := by
  filter_upwards [finite_above h.bound le_rfl h.unit.2.2] with w hw hr
  let E := {e ∈ G.events w | i+1 = 0 ∨ source e ≠ i+1}
  let A := insert 0 (amount '' E)
  have hub (x : ℝ) (hx : 0 ≤ x) (he : ∀ e ∈ E, amount e ≤ x) : x ∈ upperBounds A := by
    rintro _ (rfl|⟨e,he',rfl⟩)
    · exact hx
    · exact he _ he'
  have hn : {e ∈ E | 0 < amount e}.Nonempty := by
    by_contra hn
    have hu := hub 0 le_rfl (fun e he => le_of_not_gt fun hp => hn ⟨e,he,hp⟩)
    exact hr.not_ge (csSup_le (insert_nonempty _ _) hu)
  have hf : {e ∈ E | 0 < amount e}.Finite := hw.subset (fun _ ha => ⟨ha.1.1,ha.2⟩)
  obtain ⟨e,⟨he,hp⟩,hm⟩ := exists_max_image _ amount hf hn
  have hu := hub _ hp.le (fun a ha => (le_or_gt (amount a) 0).elim
    (fun h => h.trans hp.le) (fun h => hm _ ⟨ha,h⟩))
  exact ⟨e,he.1,he.2.resolve_left (Nat.succ_ne_zero i),
    le_antisymm (le_csSup ⟨_,hu⟩ (Or.inr ⟨e,he,rfl⟩)) (csSup_le (insert_nonempty _ _) hu)⟩

private theorem unnormalize (h : Setup G i y) :
    ENNReal.ofReal (G.beat i y) • Z G i y =
      (G.sample.map (G.rivals (i+1))).restrict (Iio y) := by
  have := sample_prob h.bound
  let μ := (G.sample.map (G.rivals (i+1))).restrict (Iio y)
  have he : ENNReal.ofReal (G.beat i y) = μ univ := by
    rw [beat,prob,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    unfold μ
    rw [Measure.restrict_apply_univ,Measure.map_apply (Prophet.rivals_meas G i) measurableSet_Iio]
    rfl
  have hn : μ univ ≠ 0 := he ▸ (ENNReal.ofReal_pos.mpr h.beat).ne'
  change ENNReal.ofReal (G.beat i y) • normalize μ = μ
  rw [he,normalize,ite_eq_right hn,smul_smul,ENNReal.mul_inv_cancel hn (measure_ne_top μ _),
    one_smul]

theorem dominate (h : Setup G i y) :
    ENNReal.ofReal (G.beat i y) • (Z G i y).restrict (Ioi 0) ≤
      Measure.sum (fun j : G.indices => G.erased i y j) := by
  rw [← Measure.restrict_smul,unnormalize h,Measure.restrict_restrict measurableSet_Ioi,
    Ioi_inter_Iio]
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.restrict_apply hs,Measure.map_apply (Prophet.rivals_meas G i)
    (hs.inter measurableSet_Ioo),Measure.sum_apply _ hs]
  refine le_trans (b := G.sample (⋃ j : G.indices, hit G i j (s ∩ Ioo 0 y))) ?_
    ((measure_iUnion_le _).trans (tsum_le_tsum fun j => hit_le h hs j j.property))
  refine measure_mono_ae ?_
  filter_upwards [rival_hit h] with w hw hm
  obtain ⟨e,he,hn,ha⟩ := hw hm.2.1
  have hj : source e ∈ G.indices := by
    rcases he with ⟨k,hk,rfl⟩|⟨p,hp,rfl⟩
    · exact Or.inr ⟨k,hk,rfl⟩
    · exact Or.inl rfl
  exact mem_iUnion.mpr ⟨⟨_,hj⟩,e,he,rfl,hn,ha.symm ▸ hm⟩

end Sharp.PS.Raise
