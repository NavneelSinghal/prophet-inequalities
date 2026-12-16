module

public import ProphetSecretary.Proofs.Games.SlotsBounded
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp

variable {G : Game} {B : ℝ} {ν : Law} {x : ℝ}

namespace Game

theorem mem_band_succ_iff {y : ℝ} (n : ℕ) :
    y ∈ band (n+1) ↔ 0 < y ∧ ⌊1/y⌋₊ = n := by
  cases n with
  | zero =>
    change 1 < y ↔ _
    by_cases hy : 0 < y
    · rw [Nat.floor_eq_iff (by positivity), Nat.cast_zero, zero_add,
        one_div_lt hy one_pos, one_div_one]
      simp [hy, hy.le]
    · exact iff_of_false (fun h => hy (zero_lt_one.trans h)) (fun h => hy h.1)
  | succ n =>
    change 1/((n:ℝ)+2) < y ∧ y ≤ 1/((n:ℝ)+1) ↔ _
    by_cases hy : 0 < y
    · rw [Nat.floor_eq_iff (by positivity), Nat.cast_succ, one_div_lt (by positivity) hy,
        le_one_div hy (by positivity), and_iff_right hy, and_comm,
        show (n:ℝ)+1+1 = n+2 by ring]
    · exact iff_of_false (fun h => hy (lt_trans (by positivity) h.1)) (fun h => hy h.1)

theorem band_disjoint : Pairwise (Function.onFun Disjoint band) := by
  intro i j hij
  refine disjoint_left.mpr ?_
  intro y hi hj
  cases i <;> cases j <;> simp only [mem_band_succ_iff, show band 0 = {0} by rfl, mem_singleton_iff] at hi hj
  · exact hij rfl
  · exact (ne_of_gt hj.1) hi
  · exact (ne_of_gt hi.1) hj
  · exact hij (congrArg Nat.succ (hi.2.symm.trans hj.2))

theorem band_cover : (⋃ k, band k) = Ici 0 := by
  ext y
  rw [mem_iUnion, mem_Ici]
  constructor
  · rintro ⟨(_|n), hn⟩
    · exact (show y = 0 from hn).symm.le
    · exact ((mem_band_succ_iff n).mp hn).1.le
  · intro hy
    rcases hy.eq_or_lt with rfl|hy
    · exact ⟨0,rfl⟩
    · exact ⟨_,(mem_band_succ_iff _).mpr ⟨hy,rfl⟩⟩

/-- Adding the intensity in each band gives the original tail, including
the open tail at zero. -/
theorem sum_band_tail (ν : Law) (hx : 0 ≤ x) :
    (∑' k, (ν.restrict (band k)) (Ioi x)) = ν (Ioi x) := by
  rw [← Measure.sum_apply _ measurableSet_Ioi, ← Measure.restrict_iUnion band_disjoint
    band_measurable, band_cover, Measure.restrict_apply measurableSet_Ioi,
    inter_eq_left.mpr (fun _ hy => hx.trans (le_of_lt hy))]

end Game

namespace PS.Slots
open Game

/-- Contribution of the extra stream to the probability of no high mark. -/
theorem band_hasProd (ν : Law) [IsFiniteMeasure ν] (hx : 0 ≤ x) :
    HasProd (fun k => maxLaw (ν.restrict (band k)) (Iic x)) (maxLaw ν (Iic x)) := by
  have he := sum_band_tail ν hx
  have hs : HasSum (fun k => (ν.restrict (band k)).real (Ioi x)) (ν.real (Ioi x)) := by
    unfold Measure.real
    rw [← he, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
    exact ENNReal.hasSum_toReal (he ▸ measure_ne_top ν _)
  simp_rw [maxLaw_Iic _ hx]
  have ht := ENNReal.tendsto_ofReal (hs.neg.exp)
  simp only [← exp_eq_exp_ℝ, Function.comp_apply] at ht
  simp_rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)] at ht
  exact ht

theorem tprod_mul_prob {f g : ℕ → ℝ≥0∞} (hf : ∀ i, f i ≤ 1) (hg : ∀ i, g i ≤ 1) :
    (∏' i, f i * g i) = (∏' i, f i) * ∏' i, g i := by
  have ha := (ENNReal.multipliable_of_le_one hf).hasProd
  have hb := (ENNReal.multipliable_of_le_one hg).hasProd
  have h := ENNReal.Tendsto.mul ha (.inr (lt_of_le_of_lt (tprod_le_one hg)
    ENNReal.one_lt_top).ne) hb (.inr (lt_of_le_of_lt (tprod_le_one hf) ENNReal.one_lt_top).ne)
  apply HasProd.tprod_eq
  simpa only [HasProd, Finset.prod_mul_distrib] using h

def streamCDF (ν : Law) (x : ℝ) :=
  ∏' k, maxLaw (ν.restrict (band k)) (Iic x)

theorem streamCDF_add (h : G.bounded B) (ν : Law) [IsFiniteMeasure ν] (hx : 0 ≤ x) :
    streamCDF (G.ν + ν) x = streamCDF G.ν x * maxLaw ν (Iic x) := by
  have := band_finite h
  have he (k : ℕ) : maxLaw ((G.ν + ν).restrict (band k)) (Iic x) =
      maxLaw (G.ν.restrict (band k)) (Iic x) * maxLaw (ν.restrict (band k)) (Iic x) := by
    rw [Measure.restrict_add, maxLaw_Iic _ hx, maxLaw_Iic _ hx, maxLaw_Iic _ hx,
      measureReal_add_apply, neg_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  simp only [streamCDF, he]
  rw [tprod_mul_prob (fun _ => prob_le_one) (fun _ => prob_le_one), (band_hasProd ν hx).tprod_eq]

def below (G : Game) (x : ℝ) (i : ℕ) : Set (ℝ × ℝ) :=
  if i ∈ G.active then univ ×ˢ Iic x else univ

def labelCDF (G : Game) (x : ℝ) :=
  ∏' i, G.clocks i (below G x i)

/-- The clock array and all Poisson samples are independent. Separating them
in the CDF avoids any need to expose private sampler indices to a policy. -/
theorem maximum_Iic (h : G.bounded B) (hx : 0 ≤ x) :
    G.sample.map G.M (Iic x) = labelCDF G x * streamCDF G.ν x := by
  have := clocks_prob h
  have := batches_prob h
  let A := univ.pi (below G x)
  let D := univ.pi (fun _ : ℕ => batchMax ⁻¹' Iic x)
  have he : G.M ⁻¹' Iic x =ᵐ[G.sample] A ×ˢ D := by
    filter_upwards [amounts_bounded h] with ω hω
    have hb : BddAbove (insert 0 (amount '' G.events ω)) := by
      refine ⟨B, ?_⟩
      rintro _ (rfl|⟨e,he,rfl⟩)
      · exact h.1
      · exact hω e he
    change (G.M ω ≤ x) ↔ (ω.1 ∈ A ∧ ω.2 ∈ D)
    constructor
    · intro hm
      have hforall (e : Event) (he : e ∈ G.events ω) : amount e ≤ x :=
        (le_csSup hb (Or.inr ⟨e,he,rfl⟩)).trans hm
      constructor
      · intro i _
        by_cases hi : i ∈ G.active
        · rw [below, ite_eq_left hi]
          exact ⟨trivial,hforall _ (mem_events.mpr ⟨.inl i,hi,rfl⟩)⟩
        · simp [below,hi]
      · intro k _
        exact (batchMax_le_iff _ _).mpr ⟨hx,fun j hj =>
          hforall _ (mem_events.mpr ⟨.inr (k,j),hj,rfl⟩)⟩
    · rintro ⟨hc,hd⟩
      apply M_le_of_forall hx
      intro e he
      obtain ⟨t,ht,rfl⟩ := mem_events.mp he
      rcases t with i|⟨k,j⟩
      · have hi : i ∈ G.active := ht
        have hci : ω.1 i ∈ below G x i := hc i trivial
        rw [below, ite_eq_left hi] at hci
        exact hci.2
      · exact ((batchMax_le_iff _ _).mp (hd k trivial)).2 j ht
  have hm (i : ℕ) : MeasurableSet (below G x i) := by
    unfold below
    split_ifs
    · exact MeasurableSet.univ.prod measurableSet_Iic
    · exact MeasurableSet.univ
  rw [Measure.map_apply G.measurable_M measurableSet_Iic, measure_congr he]
  change ((Measure.infinitePi G.clocks).prod (Measure.infinitePi G.batches)) (A ×ˢ D) = _
  rw [Measure.prod_prod, Measure.infinitePi_pi_univ _ hm, Measure.infinitePi_pi_univ _
    (t:=fun _ => batchMax ⁻¹' Iic x) (fun _ => measurable_batchMax measurableSet_Iic)]
  congr 1
  unfold streamCDF
  refine tprod_congr fun k => ?_
  change _ = (batchLaw (G.ν.restrict (band k))).map batchMax (Iic x)
  rw [Measure.map_apply measurable_batchMax measurableSet_Iic]

theorem labelCDF_slots (h : G.bounded B) (hν : positiveMarks ν B) {m : ℕ} (hm : 1 ≤ m)
    (N : ℕ) (x : ℝ) :
    labelCDF (G.slots m N ν) x =
      maxLaw ((m : ℝ≥0∞)⁻¹ • ν) (Iic x) ^ N * labelCDF G x := by
  let L := G.slots m N ν
  let f (i : ℕ) := L.clocks i (below L x i)
  let g (i : ℕ) := G.clocks i (below G x i)
  let a := maxLaw ((m : ℝ≥0∞)⁻¹ • ν) (Iic x)
  have := clocks_prob h
  have := clocks_prob (bounded_slots h hν hm N)
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  have := inv_finite ν hm
  have hf (i : ℕ) : f i ≤ 1 := prob_le_one
  have hg (i : ℕ) : g i ≤ 1 := prob_le_one
  have hprefix : (∏ i ∈ Finset.range N, f i) = a ^ N := by
    have he (i : ℕ) (hi : i ∈ Finset.range N) : f i = a := by
      obtain ⟨ha,hl⟩ := G.slots_prefix ν m N (Finset.mem_range.mp hi)
      simp [f, clocks, L, ha, hl, below, Measure.prod_prod, a]
    rw [Finset.prod_congr rfl he, Finset.prod_const, Finset.card_range]
  have hshift (i : ℕ) : f (N+i) = g i := by
    simp only [f,g,clocks,L,below,slots_active,slots_law]
  have ht := ((ENNReal.multipliable_of_le_one hf).hasProd.tendsto_prod_nat).comp
    (tendsto_add_atTop_nat N)
  have he (n : ℕ) : (∏ i ∈ Finset.range (n+N), f i) =
      a ^ N * ∏ i ∈ Finset.range n, g i := by
    rw [Nat.add_comm n N, Finset.prod_range_add, hprefix]
    simp_rw [hshift]
  simp only [Function.comp_def, he] at ht
  have hu := ENNReal.Tendsto.const_mul (a:=a ^ N)
    (ENNReal.multipliable_of_le_one hg).hasProd.tendsto_prod_nat
    (.inr (hprefix ▸ (lt_of_le_of_lt (Finset.prod_le_one
      (fun i _ => hf i)) ENNReal.one_lt_top).ne))
  exact tendsto_nhds_unique ht hu

theorem maximum_Iic_neg (G : Game) {x : ℝ} (hx : x < 0) : G.sample.map G.M (Iic x) = 0 := by
  rw [Measure.map_apply G.measurable_M measurableSet_Iic]
  have he : G.M ⁻¹' Iic x = ∅ := by
    ext ω
    exact iff_of_false (fun h => hx.not_ge ((G.M_nonneg ω).trans h)) id
  rw [he, measure_empty]

/-- Lemma lem:slots in ps/limits.tex, the equality of maxima for the full games. The proof
separates the unchanged background from the N slots without an assumption
that the total intensity of the background is finite. -/
theorem maximum_eq (h : G.bounded B) (hν : positiveMarks ν B) (m N : ℕ) (hm : 1 ≤ m) :
    let S := G.addStream (ENNReal.ofReal ((N:ℝ)/m) • ν)
    let L := G.slots m N ν
    S.sample.map S.M = L.sample.map L.M := by
  let μ := ENNReal.ofReal ((N:ℝ)/m) • ν
  let S := G.addStream μ
  have hμ : positiveMarks μ B := hν.smul ENNReal.ofReal_lt_top
  have hS := bounded_addStream h hμ
  have hL := bounded_slots h hν hm N
  have := sample_prob hS
  have := (Measure.isProbabilityMeasure_map_iff S.measurable_M.aemeasurable).mpr
    (sample_prob hS)
  have : IsFiniteMeasure μ := ⟨hμ.1⟩
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  have := inv_finite ν hm
  apply Measure.ext_of_Iic
  intro x
  by_cases hx : 0 ≤ x
  · have he : maxLaw μ (Iic x) = maxLaw ((m : ℝ≥0∞)⁻¹ • ν) (Iic x) ^ N := by
      unfold μ
      rw [maxLaw_eq ν m N hm]
      change (Measure.pi (fun _ : Fin N => maxLaw ((m : ℝ≥0∞)⁻¹ • ν))).map vectorMax (Iic x) = _
      have hp : vectorMax (N:=N) ⁻¹' Iic x = univ.pi (fun _ => Iic x) := by
        ext w
        simp [vectorMax_le_iff, hx, Pi.le_def]
      rw [Measure.map_apply measurable_vectorMax measurableSet_Iic, hp, Measure.pi_pi,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [maximum_Iic hS hx, maximum_Iic hL hx, labelCDF_slots h hν hm]
    change labelCDF G x * streamCDF (G.ν + μ) x = _ * streamCDF G.ν x
    rw [streamCDF_add h μ hx, he]
    ac_rfl
  · rw [maximum_Iic_neg _ (lt_of_not_ge hx), maximum_Iic_neg _ (lt_of_not_ge hx)]

end PS.Slots
end Sharp
