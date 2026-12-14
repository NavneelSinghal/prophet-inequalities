module

public import ProphetSecretary.Prices
public import ProphetSecretary.Proofs.Games.Rate
public import ProphetSecretary.Proofs.Games.CutTime

/-! No-success probabilities at a fixed state and along a price path. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Approx
open Game PS

variable {E : Normal} {G : Game} {B s : ℝ} {S : Set ℕ}

theorem atom_zero {μ : Law} (h : Offer μ) : μ.real {0} = 1 - μ.real (Ioi 0) := by
  have := h.1
  rw [← probReal_univ (μ := μ),← measureReal_compl measurableSet_Ioi,compl_Ioi]
  refine measureReal_congr (h.2.1.mono fun x hx => ?_)
  exact ⟨fun h => (mem_singleton_iff.mp h).le,fun h => le_antisymm h hx⟩

theorem fail_eq (h : G.bounded B) (hν : positiveMarks G.ν B)
    (hS : S ⊆ G.active) (hs : s ∈ Icc 0 1) :
    fail G S s = ((G.subset S s).sample.map (G.subset S s).M).real (Iic 0) := by
  let F := G.subset S s
  have hf : F.bounded B := bounded_subset h S hs
  have : IsFiniteMeasure G.ν := ⟨hν.1⟩
  have : IsFiniteMeasure F.ν := ⟨by
    simp only [F,Game.subset,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.1⟩
  have he : F.ν.real (Ioi 0) = s * G.ν.real univ := by
    have hu : G.ν (Ioi 0) = G.ν univ :=
      measure_congr (hν.2.mono fun _ hy => ⟨fun _ => trivial,fun _ => hy.1⟩)
    rw [measureReal_def,show F.ν = ENNReal.ofReal s • G.ν from rfl,smul_apply,
      smul_eq_mul,hu,ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.1]
    rfl
  change _ = (F.sample.map F.M).real (Iic 0)
  rw [measureReal_def,Measure.map_apply F.measurable_M measurableSet_Iic]
  change _ = prob F.sample (fun w => F.M w ≤ 0)
  rw [maximum_cdf hf le_rfl,he,neg_mul_eq_neg_mul,fail,mul_comm]
  change _ * _ = (∏' i : ↥(G.active ∩ S), (1 - (G.law i).real (Ioi 0))) * _
  rw [inter_eq_right.mpr hS]
  exact congrArg (· * _) (tprod_congr fun i => atom_zero (h.2.2.1 _ (hS i.property)).1)

theorem fail_full (h : G.bounded B) (hν : positiveMarks G.ν B) :
    fail G G.active 1 = (G.sample.map G.M).real (Iic 0) := by
  simpa [Game.subset] using fail_eq h hν (Subset.refl _) ⟨zero_le_one,le_rfl⟩

def factor (G : Game) (S : Set ℕ) (i : ℕ) := S.mulIndicator (fun i => (G.law i).real {0}) i

theorem factor_bounds (h : G.bounded B) (hS : S ⊆ G.active) (i : ℕ) :
    factor G S i ∈ Icc (0:ℝ) 1 := by
  unfold factor
  by_cases hi : i ∈ S
  · have := (h.2.2.1 i (hS hi)).1.1
    rw [mulIndicator_of_mem hi]
    exact ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  simp [hi]

theorem factor_prod (h : G.bounded B) (hS : S ⊆ G.active) :
    HasProd (factor G S) (∏' i : S, (G.law i).real {0}) := by
  let f (i : ℕ) := ENNReal.ofReal (factor G S i)
  have hf (i : ℕ) : f i ≤ 1 := ENNReal.ofReal_le_one.mpr (factor_bounds h hS i).2
  have ht := (ENNReal.tendsto_toReal ((tprod_le_one hf).trans_lt ENNReal.one_lt_top).ne).comp
    (ENNReal.multipliable_of_le_one hf).hasProd
  have hp : HasProd (factor G S) (∏' i, f i).toReal := by
    have he (i : ℕ) : (f i).toReal = factor G S i :=
      ENNReal.toReal_ofReal (factor_bounds h hS i).1
    simpa only [Function.comp_def,ENNReal.toReal_prod,he] using! ht
  rw [tprod_subtype S (fun i => (G.law i).real {0})]
  exact hp.multipliable.hasProd

theorem probLeft_mem (h : G.bounded B) (hν : positiveMarks G.ν B)
    (hs : s ∈ Icc 0 1) (w : Sample) :
    probLeft G s w ∈ Icc ((G.sample.map G.M).real (Iic 0)) 1 := by
  let T := G.pending w (1-s)
  have ht : T ⊆ G.active := fun _ hi => hi.1
  change fail G T s ∈ _
  constructor
  · rw [← fail_full h hν,fail,fail]
    have he : exp (-1 * G.ν.real univ) ≤ exp (-s * G.ν.real univ) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs.2) measureReal_nonneg)
    have hl := factor_prod h (Subset.refl _)
    have hu := factor_prod h ht
    refine mul_le_mul he ?_ ?_ (exp_pos _).le
    · refine le_of_tendsto_of_tendsto hl hu (.of_forall fun a => ?_)
      refine Finset.prod_le_prod₀ (fun i _ => (factor_bounds h (Subset.refl _) i).1) ?_
      intro i _
      by_cases hi : i ∈ T
      · simp [factor,hi,ht hi]
      · simpa [factor,hi] using (factor_bounds h (Subset.refl _) i).2
    exact ge_of_tendsto hl (.of_forall fun _ => Finset.prod_nonneg fun i _ =>
      (factor_bounds h (Subset.refl _) i).1)
  have := sample_prob (bounded_subset h T hs)
  rw [fail_eq h hν ht hs,measureReal_def,Measure.map_apply
    (G.subset T s).measurable_M measurableSet_Iic]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

theorem measurable_probLeft (h : G.bounded B) :
    Measurable (fun z : Sample × ℝ => probLeft G z.2 z.1) := by
  let S (z : Sample × ℝ) := G.pending z.1 (1-z.2)
  have hm (i : ℕ) : Measurable (fun z => factor G (S z) i) := by
    have he : MeasurableSet {z | i ∈ S z} := (MeasurableSet.const _).inter
      (measurableSet_lt (measurable_const.sub measurable_snd)
        ((measurable_pi_apply i).comp measurable_fst.fst).fst)
    exact Measurable.ite he measurable_const measurable_const
  refine Measurable.mul (by fun_prop : Measurable (fun z : Sample × ℝ => exp (-z.2 * G.ν.real univ)))
    (measurable_of_tendsto_metrizable (fun n => Finset.measurable_fun_prod
      (Finset.range n) fun i _ => hm i) (tendsto_pi_nhds.mpr fun z => ?_))
  exact (factor_prod h (S := S z) (fun _ hi => hi.1)).tendsto_prod_nat

theorem measurable_price (h : G.bounded B) (hb : G.bonus = 0) :
    Measurable (fun z : Sample × ℝ => price G (max 0 (min 1 z.2)) z.1) := by
  let u (z : Sample × ℝ) := max 0 (min 1 z.2)
  have hu : Measurable u := measurable_const.max (measurable_const.min measurable_snd)
  have he (z : Sample × ℝ) : max 0 (min 1 (u z)) = u z :=
    by simp [u]
  have hp : Measurable (fun z : Sample × ℝ => fun i => 1-u z < (z.1.1 i).1) :=
    Measurable.of_eval fun i => measurableSet_setOfPred.mp (measurableSet_lt
      (measurable_const.sub hu) ((measurable_pi_apply i).comp measurable_fst.fst).fst)
  simpa only [Function.comp_def,he] using! (Cut.measurable_v h hb).comp (hp.prodMk hu)

end Sharp.Prices.Approx
