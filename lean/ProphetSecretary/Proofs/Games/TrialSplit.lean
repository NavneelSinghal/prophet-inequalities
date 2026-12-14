module

public import ProphetSecretary.Proofs.Games.NextCompare
public import ProphetSecretary.Proofs.Games.NextDensity

/-! First arrival decomposition for bounded signed payoffs. Apply the
nonnegative decomposition separately to each part. The density of the
remaining game is common to both parts. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Next
open Game

def realMean (G : Game) (f : Set Event → ℝ) :=
  ∫ w, f (offers G w) ∂law G

def realPart (G : Game) (f : Set Event → ℝ) (j : ℕ) (p : ℝ × ℝ) :=
  (1-p.1)^(G.without j).active.ncard * Real.exp (-(G.ν.real univ)*p.1) *
    realMean (rest G (point j p)) (fun E => f (insert (point j p) (advance p.1 '' E)))

variable {G : Game} {B K : ℝ} {j : ℕ} {f : Set Event → ℝ}

private theorem finite_mark (h : G.bounded B) (hν : G.ν univ < ⊤) (hj : j ∈ G.indices) :
    IsFiniteMeasure (G.marks j) := by
  cases j with
  | zero => exact ⟨hν⟩
  | succ i =>
    have := (h.2.2.1 i (by simpa [indices] using hj)).1.1
    change IsFiniteMeasure (G.law i)
    infer_instance

private theorem insert_meas (h : G.bounded B) (hν : G.ν univ < ⊤)
    (hf : Measurable (fun w : Draw => f (offers G w))) (hj : j ∈ G.indices) :
    Measurable (fun z : (ℝ × ℝ) × Draw =>
      f (insert (point j z.1) (offers (G.without j) z.2))) := by
  cases j with
  | zero =>
    have he (p : ℝ × ℝ) (w : Draw) : insert (point 0 p) (offers (G.without 0) w) =
        offers G (w.1,push p w.2) := by
      simp [offers,pointsOf,push_cloud,without,union_insert,point]
    simp_rw [he]
    refine hf.comp (show Measurable (fun z : (ℝ × ℝ) × Draw =>
      (z.2.1,push z.1 z.2.2)) from measurable_snd.fst.prodMk ?_)
    refine Measurable.prodMk (by fun_prop) (Measurable.of_eval fun i => ?_)
    cases i
    · exact measurable_fst
    · rename_i i
      exact (measurable_pi_apply i).comp measurable_snd.snd.snd
  | succ i =>
    have hi : i ∈ G.active := by simpa [indices] using hj
    simp_rw [← offers_putLabel hi]
    exact hf.comp (putLabel_map h hν hi).measurable

private theorem after_set (H : Game) :
    MeasurableSet {z : (ℝ × ℝ) × Draw |
      z.2 ∈ afterLabels H z.1.1 ×ˢ afterBatch z.1.1} := by
  have he (z : (ℝ × ℝ) × Draw) :
      z.2 ∈ afterLabels H z.1.1 ×ˢ afterBatch z.1.1 ↔
      (∀ i ∈ H.active, z.1.1 < (z.2.1 i).1) ∧
        ∀ k < z.2.2.1, z.1.1 < (z.2.2.2 k).1 := by
    refine ⟨fun hz => ⟨hz.1,fun k hk => hz.2 _ ⟨k,hk,rfl⟩⟩,?_⟩
    rintro ⟨hl,hs⟩
    refine ⟨hl,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact hs k hk
  simp_rw [he]
  rw [measurableSet_setOfPred]
  refine Measurable.and (Measurable.forall fun i => Measurable.forall fun _ => ?_)
    (Measurable.forall fun k => Measurable.imp ?_ ?_)
  · exact measurableSet_setOfPred.mp (measurableSet_lt measurable_fst.fst
      ((measurable_pi_apply i).comp measurable_snd.fst).fst)
  · exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const measurable_snd.snd.fst)
  · exact measurableSet_setOfPred.mp (measurableSet_lt measurable_fst.fst
      ((measurable_pi_apply k).comp measurable_snd.snd.snd).fst)

private def plus (f : Set Event → ℝ) : Test := fun E => ENNReal.ofReal (f E)
private def partialMean (G : Game) (f : Set Event → ℝ) (j : ℕ) (p : ℝ × ℝ) :=
  (onAfter (G.without j) (plus f) (point j p)).toReal

private theorem partial_spec (h : G.bounded B) (hν : G.ν univ < ⊤)
    (hf : Measurable (fun w : Draw => f (offers G w))) (hk : ∀ E, |f E| ≤ K)
    (hj : j ∈ G.indices) :
    Integrable (partialMean G f j) (uniform.prod (G.marks j)) ∧
    (∫ p, partialMean G f j p ∂uniform.prod (G.marks j)) = (earliestPart G (plus f) j).toReal ∧
    earliestPart G (plus f) j ≠ ⊤ := by
  have := finite_mark h hν hj
  let H := G.without j
  have := law_prob (G := H) (bounded_without h j) hν
  let r (p : ℝ × ℝ) := onAfter H (plus f) (point j p)
  have hm : Measurable r := by
    have hg := (insert_meas h hν hf hj).ennreal_ofReal.indicator (after_set H)
    have hu := hg.lintegral_prod_right' (ν := law H)
    convert hu using 1
    funext p
    unfold r onAfter
    rw [← lintegral_indicator
      ((afterLabels_meas H _).prod (afterBatch_meas _))]
    rfl
  have hb (p : ℝ × ℝ) : r p ≤ ENNReal.ofReal K := by
    unfold r onAfter
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal K) (fun w =>
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hk _)))).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact mul_le_of_le_one_right' prob_le_one
  refine ⟨Integrable.of_bound hm.ennreal_toReal.aestronglyMeasurable
    (ENNReal.ofReal K).toReal (.of_forall fun p => ?_),
    integral_toReal hm.aemeasurable (.of_forall fun p => (hb p).trans_lt ENNReal.ofReal_lt_top),
    ?_⟩
  · rw [partialMean,norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb p)
  · refine ne_of_lt ((lintegral_mono hb).trans_lt ?_)
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

private theorem partial_density (h : G.bounded B) (ha : G.active.Finite)
    (hν : G.ν univ < ⊤) (hf : Measurable (fun w : Draw => f (offers G w)))
    (hj : j ∈ G.indices) {p : ℝ × ℝ} (ht : p.1 ∈ Ioo (0:ℝ) 1) :
    partialMean G f j p =
      (1-p.1)^(G.without j).active.ncard * Real.exp (-(G.ν.real univ)*p.1) *
        (∫⁻ w, ENNReal.ofReal (f (insert (point j p)
          (advance p.1 '' offers (rest G (point j p)) w))) ∂law (rest G (point j p))).toReal := by
  let e := point j p
  have ho : Obs G (plus f) := hf.ennreal_ofReal
  have hh := after_density (bounded_without h j) (ha.subset (fun _ hi => hi.1)) hν
    (e := e) ⟨ht.1.le,ht.2⟩ _ (obs_insert ho (e := e) hj)
  have heq (w : Draw) : offers (G.without j) w = offers (rest G e) w := by
    simp [offers,rest,Game.subset,e,point,source]
  have hl : law (future (G.without j) e.1) = law (rest G e) := by
    simp [law,rest,Game.subset,future,e,point,source]
  simp_rw [heq,hl] at hh
  rw [partialMean,hh,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr (show e.1 ≤ 1 from ht.2.le)) _) (exp_pos _).le)]
  rfl

private theorem part_eq (h : G.bounded B) (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    (hf : Measurable (fun w : Draw => f (offers G w))) (hk : ∀ E, |f E| ≤ K)
    (hj : j ∈ G.indices) :
    realPart G f j =ᵐ[uniform.prod (G.marks j)]
      partialMean G f j - partialMean G (-f) j := by
  have := finite_mark h hν hj
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
    rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with p hp
  let e := point j p
  let R := rest G e
  have := law_prob (G := R) (bounded_rest h (e := e) hp) (rate_rest hν e)
  have hm : Measurable (fun w : Draw =>
      f (insert e (advance p.1 '' offers R w))) := by
    have he (w : Draw) : offers R w = offers (G.without j) w := by
      simp [offers,R,rest,Game.subset,e,point,source]
    simp_rw [he,← move_offers]
    exact (insert_meas h hν hf hj).comp (measurable_const.prodMk (moved_meas _ _))
  have hi := Integrable.of_bound (μ := law R) hm.aestronglyMeasurable K
    (.of_forall fun w => by rw [Real.norm_eq_abs]; apply hk)
  rw [Pi.sub_apply,partial_density h ha hν hf hj hp,
    partial_density (f := -f) h ha hν hf.neg hj hp,← mul_sub]
  exact congrArg (_ * ·) (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi)

theorem integrable_realPart (h : G.bounded B) (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    {f : Set Event → ℝ} (hf : Measurable (fun w : Draw => f (offers G w)))
    {K : ℝ} (hk : ∀ E, |f E| ≤ K) {j : ℕ} (hj : j ∈ G.indices) :
    Integrable (realPart G f j) (uniform.prod (G.marks j)) := by
  have hn := partial_spec (f := -f) h hν hf.neg (K := K)
    (fun E => by simpa using hk E) hj
  exact ((partial_spec h hν hf hk hj).1.sub hn.1).congr (part_eq h ha hν hf hk hj).symm

private theorem integral_part (h : G.bounded B) (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    (hf : Measurable (fun w : Draw => f (offers G w))) (hk : ∀ E, |f E| ≤ K)
    (hj : j ∈ G.indices) :
    (∫ p, realPart G f j p ∂uniform.prod (G.marks j)) =
      (earliestPart G (plus f) j).toReal - (earliestPart G (plus (-f)) j).toReal := by
  have hp := partial_spec h hν hf hk hj
  have hn := partial_spec (f := -f) h hν hf.neg (K := K)
    (fun E => by simpa using hk E) hj
  rw [integral_congr_ae (part_eq h ha hν hf hk hj)]
  simp only [Pi.sub_apply,integral_sub hp.1 hn.1,hp.2.1,hn.2.1]

private theorem split_partial (h : G.bounded B) (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    (hf : Measurable (fun w : Draw => f (offers G w))) (h0 : f ∅ = 0)
    (hk : ∀ E, |f E| ≤ K) :
    (mean G (plus f)).toReal =
      (earliestPart G (plus f) 0).toReal +
        ∑ i ∈ ha.toFinset, (earliestPart G (plus f) (i+1)).toReal := by
  have ho : Obs G (plus f) := hf.ennreal_ofReal
  have hz : plus f ∅ = 0 := by simp [plus,h0]
  have hi (i : ℕ) (hi : i ∈ ha.toFinset) : earliestPart G (plus f) (i+1) ≠ ⊤ :=
    (partial_spec h hν hf hk (j := i+1) (Or.inr ⟨i,ha.mem_toFinset.mp hi,rfl⟩)).2.2
  have hs := (partial_spec h hν hf hk (j := 0) (mem_insert _ _)).2.2
  rw [split_mean h ha hν ho]
  simp only [hz,ite_self,lintegral_zero,zero_add]
  rw [ENNReal.toReal_add hs (ENNReal.sum_ne_top.mpr hi),ENNReal.toReal_sum hi]

theorem split_real (h : G.bounded B) (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    {f : Set Event → ℝ} (hf : Measurable (fun w : Draw => f (offers G w))) (h0 : f ∅ = 0)
    {K : ℝ} (hk : ∀ E, |f E| ≤ K) :
    realMean G f = (∫ p, realPart G f 0 p ∂uniform.prod G.ν) +
      ∑ i ∈ ha.toFinset, ∫ p, realPart G f (i+1) p ∂uniform.prod (G.law i) := by
  have := law_prob h hν
  have hi := Integrable.of_bound (μ := law G) hf.aestronglyMeasurable K
    (.of_forall fun w => by rw [Real.norm_eq_abs]; apply hk)
  have he : realMean G f = (mean G (plus f)).toReal - (mean G (plus (-f))).toReal :=
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
  rw [he,split_partial h ha hν hf h0 hk,
    split_partial (f := -f) h ha hν hf.neg (by simp [h0]) (K := K)
      (fun E => by simpa using hk E),
    add_sub_add_comm,← Finset.sum_sub_distrib]
  exact congrArg₂ (· + ·) (integral_part h ha hν hf hk (j := 0) (mem_insert _ _)).symm
    (Finset.sum_congr rfl fun i hi => (integral_part h ha hν hf hk (j := i+1)
      (Or.inr ⟨i,ha.mem_toFinset.mp hi,rfl⟩)).symm)

end Sharp.PS.Next
