module

public import ProphetSecretary.Proofs.Prices.ApproxMaximum
public import ProphetSecretary.Proofs.Prices.CrossingsData
public import ProphetSecretary.Proofs.Prices.AreaData
public import ProphetSecretary.Proofs.Prices.MovementFirst
public import ProphetSecretary.Proofs.Games.FiniteTime
import all ProphetSecretary.Proofs.Games.SmallMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Failure probabilities, duration and the time needed to reach a price
in a finite approximation of the ordinary game. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Crossings
open Game PS Movement

variable {E : Normal} {n : ℕ} {G : Game} {A S : Finset ℕ}

private theorem finite_count {B : ℝ} (h : G.bounded B) (hf : G.active.Finite)
    (hz : G.ν = 0) : G.finiteCount := by
  rw [finiteCount,intensity,hz,zero_add,Measure.sum_apply _ measurableSet_Ioi,
    tsum_eq_sum (s := hf.toFinset) (fun i hi => by
      rw [ite_eq_right (by simpa using hi : i ∉ G.active)]; simp)]
  refine ENNReal.sum_lt_top.mpr fun i hi => ?_
  have hi' := hf.mem_toFinset.mp hi
  have := (h.2.2.1 i hi').1.1
  rw [ite_eq_left hi']
  exact measure_lt_top _ _

private theorem approx_cdf (h : E.valid) (hn : 0 < n) (hA : (A : Set ℕ) = (approx E n).active)
    {x : ℝ} (hx : x ∈ Ico 0 E.a) :
    (∏ i ∈ A, (1-((approx E n).law i).real (Ioi x))) = E.q := by
  let G := approx E n
  have hz : G.ν = 0 := rfl
  have : IsFiniteMeasure G.ν := by rw [hz]; infer_instance
  have he : (G.sample.map G.M).real (Iic x) = E.q := by
    rw [Approx.maximum_eq h n hn,Normal.O,measureReal_def,
      Measure.map_apply E.ordinary.measurable_M measurableSet_Iic]
    refine measureReal_congr ?_
    filter_upwards [Area.ordinary_gap h] with z hz
    exact ⟨fun hle => hz.resolve_right (fun ha => hx.2.not_ge (ha.trans hle)),
      fun h0 => le_trans h0.le hx.1⟩
  rw [measureReal_def,Measure.map_apply G.measurable_M measurableSet_Iic] at he
  change prob G.sample (fun w => G.M w ≤ x) = E.q at he
  rw [maximum_cdf (Approx.approx_bound h hn) hx.1] at he
  change (A : Set ℕ) = G.active at hA
  rw [hz,← hA] at he
  change (∏' i : A, (1-(G.law i).real (Ioi x))) * exp (-(0 : Law).real (Ioi x)) = E.q at he
  rw [A.tprod_subtype (fun i => 1-(G.law i).real (Ioi x))] at he
  simpa using he

private theorem approx_props (h : E.valid) (hn : 0 < n) (hA : (A : Set ℕ) = (approx E n).active) :
    let G := approx E n
    Setup G ∧ (∀ i ∈ G.active, ∀ᵐ y ∂G.law i, y = 0 ∨ E.a ≤ y) ∧ Q G A = E.q := by
  let G := approx E n
  have hb : G.bounded E.G.V := Approx.approx_bound h hn
  have hf : G.active.Finite := hA ▸ A.finite_toSet
  have hz : G.ν = 0 := rfl
  have ha := (Area.d_pos h).trans (Area.d_lt h)
  have he : Q G A = E.q := approx_cdf h hn hA ⟨le_rfl,ha⟩
  have hq : 0 < Q G A := he.symm ▸ (Area.q_range h).1
  have hl (i : ℕ) (hi : i ∈ G.active) : success G i < 1 := by
    have := (hb.2.2.1 i hi).1.1
    have hu : success G i ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    exact hu.lt_of_ne (fun he' => hq.ne' (Finset.prod_eq_zero (Finset.mem_coe.mp (hA.symm ▸ hi))
      (sub_eq_zero.mpr he'.symm)))
  refine ⟨⟨⟨⟨⟨_,hb⟩,h.1.1.2.1,by rw [hz]; simp⟩,h.2.1,finite_count hb hf hz⟩,
    hz,hf,hl⟩,?_,he⟩
  intro i hi
  have ho := (hb.2.2.1 i hi).1
  have := ho.1
  filter_upwards [ho.2.1,Cal.support_ae (G.law i)] with y hy hs
  rcases hy.eq_or_lt with hy|hy
  · exact Or.inl hy.symm
  right
  by_contra! hya
  obtain ⟨ε,hε,hε'⟩ := exists_between (lt_min hy (sub_pos.mpr hya))
  let x := y+ε
  have hx : x ∈ Ico 0 E.a := ⟨(add_pos hy hε).le,by unfold x; linarith [(lt_min_iff.mp hε').2]⟩
  have hp : 0 < (G.law i).real (Ioc 0 x) := by
    refine ENNReal.toReal_pos (ne_of_gt ((hs ε hε).trans_le (measure_mono ?_)))
      (measure_ne_top _ _)
    exact fun _ ht => ⟨(sub_pos.mpr (lt_min_iff.mp hε').1).trans ht.1,ht.2.le⟩
  have hlt : (G.law i).real (Ioi x) < (G.law i).real (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hx.1,measureReal_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi]
    exact lt_add_of_pos_left _ hp
  have hh : Q G A < ∏ j ∈ A, (1-(G.law j).real (Ioi x)) := by
    refine Finset.prod_lt_prod₀ (fun j hj => sub_pos.mpr (hl j (hA ▸ hj))) ?_
      ⟨i,Finset.mem_coe.mp (hA.symm ▸ hi),sub_lt_sub_left hlt _⟩
    intro j hj
    have := (hb.2.2.1 j (hA ▸ hj)).1.1
    exact sub_le_sub_left (measureReal_mono (Ioi_subset_Ioi hx.1)) _
  exact hh.ne (he.trans (approx_cdf h hn hA hx).symm)

private theorem active_finite (E : Normal) (n : ℕ) : (approx E n).active.Finite :=
  (finite_Iio n).union ((Approx.base_finite E n).image (fun i => n+i))

theorem approx_basic (h : E.valid) (hn : 0 < n) :
    let G := approx E n
    Setup G ∧ (∀ i ∈ G.active, ∀ᵐ y ∂G.law i, y = 0 ∨ E.a ≤ y) ∧
    (∑' i : G.active, -log (1-success G i)) = E.rate := by
  let G := approx E n
  let A := (active_finite E n).toFinset
  have hA : (A : Set ℕ) = G.active := (active_finite E n).coe_toFinset
  obtain ⟨hu,hl,hq⟩ := approx_props h hn hA
  refine ⟨hu,hl,?_⟩
  change (∑' i : G.active, -log (1-success G i)) = -log E.q
  rw [← hA]
  change (∑' i : A, -log (1-success G i)) = -log E.q
  rw [A.tsum_subtype (fun i => -log (1-success G i)),← hq,Q,Real.log_prod
    (fun i hi => (sub_pos.mpr (hu.success_lt i (hA ▸ hi))).ne'),Finset.sum_neg_distrib]

private theorem duration_lower {r : ℝ} (h : Setup G) (hS : (S : Set ℕ) ⊆ G.active)
    (hr : (∑' i : G.active, -log (1-success G i)) = r) :
    T₀ r ≤ duration G S := by
  let k (i : ℕ) := -log (1-success G i)
  have he : (∑ i ∈ h.finite.toFinset, k i) = r := by
    refine Eq.trans ?_ hr
    rw [tsum_subtype G.active k,tsum_eq_sum (s:=h.finite.toFinset)]
    · exact Finset.sum_congr rfl fun _ hi => (indicator_of_mem (h.finite.mem_toFinset.mp hi) k).symm
    · exact fun _ hi => indicator_of_notMem (mt h.finite.mem_toFinset.mpr hi) _
  have hs : ∑ i ∈ S, k i ≤ r := by
    rw [← he]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => h.finite.mem_toFinset.mpr (hS hi))
      (fun i hi _ => neg_nonneg.mpr (log_nonpos
        (sub_pos.mpr (h.success_lt i (h.finite.mem_toFinset.mp hi))).le
        (sub_le_self _ measureReal_nonneg)))
  unfold T₀ Movement.duration
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((continuous_surv G S).intervalIntegrable _ _) ?_
  intro u hu
  refine le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) hu.1)) ?_
  rw [← Finset.sum_neg_distrib,Finset.sum_mul,Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) ?_
  intro i hi
  have hp := sub_pos.mpr (h.success_lt i (hS hi))
  have hh := convexOn_exp.2 (mem_univ (log (1-success G i))) (mem_univ (0:ℝ))
    hu.1 (sub_nonneg.mpr hu.2) (add_sub_cancel ..)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,exp_zero,smul_eq_mul,exp_log hp,
    mul_comm u (log (1-success G i))] at hh
  simp only [k,neg_neg]
  linarith only [hh]

private theorem chord (h : Setup G) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (S : Finset ℕ)
    (hS : (S : Set ℕ) ⊆ G.active) : surv G S u ≤ 1 - u + u * Q G S := by
  induction S using Finset.induction_on with
  | empty => simp [surv,Q]
  | @insert i S hi ih =>
    have hS' : (S : Set ℕ) ⊆ G.active := fun _ hj => hS (Finset.mem_insert_of_mem hj)
    have hq : Q G S ≤ 1 := by
      simpa [Q,surv] using (surv_mem h.success_lt hS' (right_mem_Icc.mpr zero_le_one)).2
    have hp : 0 ≤ success G i := measureReal_nonneg
    have hl := (h.success_lt i (hS (Finset.mem_insert_self _ _))).le
    have hn := sub_nonneg.mpr ((mul_le_of_le_one_left hp hu.2).trans hl)
    rw [surv,Q,Finset.prod_insert hi,Finset.prod_insert hi]
    refine (mul_le_mul_of_nonneg_left (ih hS') hn).trans ?_
    change _ ≤ 1-u+u*((1-success G i)*Q G S)
    linarith only [mul_nonneg (mul_nonneg hu.1 hp) (mul_nonneg (sub_nonneg.mpr hu.2)
      (sub_nonneg.mpr hq))]

private theorem duration_upper (h : Setup G) (hA : (A : Set ℕ) ⊆ G.active) :
    duration G A ≤ (1+Q G A)/2 := by
  have hi : IntervalIntegrable (fun u : ℝ => 1-u) volume 0 1 :=
    intervalIntegrable_const.sub (continuous_id'.intervalIntegrable _ _)
  have hj : IntervalIntegrable (fun u : ℝ => u*Q G A) volume 0 1 :=
    (continuous_id'.intervalIntegrable _ _).mul_const _
  have hh := intervalIntegral.integral_mono_on zero_le_one
    ((continuous_surv G A).intervalIntegrable _ _) (hi.add hj)
    (fun _ hu => chord h hu A hA)
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable _ _),intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const,integral_id,smul_eq_mul] at hh
  exact hh.trans_eq (by ring)

private theorem value_zero (h : E.valid) (hn : 0 < n) :
    let G := approx E n
    G.v G.active 0 ≤ E.Mo := by
  let G := approx E n
  let F := G.subset G.active 0
  have hb : F.bounded E.G.V := bounded_subset (Approx.approx_bound h hn) _ ⟨le_rfl,zero_le_one⟩
  have hp := Small.prophet_upper hb (show F.bonus = 0 from h.1.1.2.1)
  refine hp.trans ?_
  have he : F = {G with J := 0} := by
    have hz : G.ν = 0 := rfl
    simp [F,Game.subset,hz]
  have hi : (∫ w, G.M w ∂G.sample) = E.Mo := by
    calc
      _ = ∫ y, id y ∂G.sample.map G.M :=
        (integral_map G.measurable_M.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = ∫ y, id y ∂E.ordinary.sample.map E.O := by rw [Approx.maximum_eq h n hn]
      _ = E.Mo := integral_map E.ordinary.measurable_M.aemeasurable
        measurable_id.aestronglyMeasurable
  rw [P,he]
  change 0 + (∫ w, G.M w ∂G.sample) ≤ E.Mo
  rw [zero_add,hi]

private theorem speed {s t : ℝ} (h : Setup G) (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) t) :
    G.v G.active t - G.v G.active s ≤ t-s := by
  obtain ⟨B,hb⟩ := h.unit.1.1
  have he := v_finite_estimate hb h.unit.1.2.1 (by simp [positiveMarks,h.zero])
    G.active ht ⟨hs.1,hs.2.trans ht.2⟩
  simpa [h.unit.2.1,h.zero,abs_of_nonneg (sub_nonneg.mpr hs.2)] using (le_abs_self _).trans he

private theorem first_zero (h : Setup G) (hA : (A : Set ℕ) = G.active) :
    firstValue G A 0 ≤ G.v G.active 0 := by
  by_contra! hlt
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min zero_lt_one (sub_pos.mpr hlt))
  have hs : u ∈ Ioc (0:ℝ) 1 := ⟨hu,(lt_min_iff.mp hu').1.le⟩
  have he := firstValue_le h.unit h.zero h.success_lt hA.subset hs
  rw [Flow.continuation,hA] at he
  have hm := speed h (Ioc_subset_Icc_self hs) ⟨le_rfl,hu.le⟩
  have hh : firstValue G A 0 ≤ firstValue G A u := by
    unfold firstValue
    exact add_le_add (mul_le_mul_of_nonneg_right hu.le
      (duration_mem h.success_lt hA.subset).1.le) le_rfl
  linarith only [hh,hm,he,(lt_min_iff.mp hu').2]

private theorem first_bound (h : E.valid) (hn : 0 < n) {t y : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hy : y ≤ E.a)
    (hv : y ≤ (approx E n).v (approx E n).active t) :
    y ≤ E.Mo + t*((1+E.q)/2) := by
  let G := approx E n
  let A := (active_finite E n).toFinset
  have hA : (A : Set ℕ) = G.active := (active_finite E n).coe_toFinset
  obtain ⟨hu,hl,hq⟩ := approx_props h hn hA
  rcases ht.1.eq_or_lt with he|hp
  · rw [← he] at hv ⊢
    simpa using hv.trans (value_zero h hn)
  have he : y ≤ firstValue G A t := by
    apply firstValue_ge hu.unit hu.zero ((Area.d_pos h).trans (Area.d_lt h))
      (fun i hi => ⟨hu.success_lt i hi,hl i hi⟩) hA.subset ⟨hp,ht.2⟩ hy
    rwa [Flow.continuation,hA]
  have h₀ := (first_zero hu hA).trans (value_zero h hn)
  have hd := duration_upper hu hA.subset
  rw [hq] at hd
  refine he.trans ?_
  unfold firstValue at h₀ ⊢
  linarith only [h₀,mul_le_mul_of_nonneg_left hd hp.le]

/-- Reserve the last part of the interval for the increase above the larger of
the mean maximum and the minimum positive offer. In the remaining part, the
first positive offer suffices to attain the lower target. -/
theorem approx_sigma (h : E.valid) (hn : 0 < n) {t x : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hx : x ≤ (approx E n).v (approx E n).active t) : (data E).σ x ≤ t := by
  let G := approx E n
  let p := pos (x-max E.a E.Mo)
  have hu : Setup G := (approx_basic h hn).1
  have ht' := speed hu ht ⟨le_rfl,ht.1⟩
  have hp : p ≤ t := by
    refine max_le ?_ ht.1
    have hh := value_zero h hn
    linarith only [hh,hx,ht',le_max_right E.a E.Mo]
  have hr : t-p ∈ Icc (0:ℝ) t := ⟨sub_nonneg.mpr hp,sub_le_self _ (le_max_right _ _)⟩
  have hv : min x E.a ≤ G.v G.active (t-p) := by
    have hle : p ≤ x - min x E.a := max_le
      (sub_le_sub_left ((min_le_right _ _).trans (le_max_left _ _)) _) (sub_nonneg.mpr (min_le_left _ _))
    linarith only [hle,hx,speed hu ht hr]
  have hh := first_bound h hn ⟨hr.1,hr.2.trans ht.2⟩ (min_le_right _ _) hv
  have hq := add_pos zero_lt_one (Area.q_range h).1
  rw [Data.σ,Area.q_eq h]
  change 2 * pos (min x E.a - E.Mo) / (1 + E.q) + p ≤ t
  rw [← le_sub_iff_add_le,div_le_iff₀ hq]
  unfold pos
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact max_le (by linarith only [hh]) (by rw [mul_zero]; exact mul_nonneg hr.1 hq.le)

theorem approx_setup (h : E.valid) (hn : 0 < n) :
    let G := approx E n
    Setup G ∧ (∀ i ∈ G.active, ∀ᵐ y ∂G.law i, y = 0 ∨ E.a ≤ y) ∧
    ∀ S : Finset ℕ, (S : Set ℕ) ⊆ G.active →
      T₀ E.rate ≤ Movement.duration G S ∧
      ∀ x : ℝ, E.d < x → (data E).σ x ≤ cut G S x ∨ 1 ≤ cut G S x := by
  obtain ⟨hu,hl,hr⟩ := approx_basic h hn
  refine ⟨hu,hl,fun S hS => ⟨duration_lower hu hS hr,?_⟩⟩
  intro x _
  by_contra! hbad
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hbad.1 hbad.2)
  have ht₀ : t ∈ Icc (0:ℝ) 1 :=
    ⟨(facts hu hS x).1.1.trans ht.le,(lt_min_iff.mp ht').2.le⟩
  have hv : x ≤ (approx E n).v S t :=
    le_of_not_gt fun hlt => ht.not_ge (((facts hu hS x).2 t ht₀).1 hlt)
  exact (lt_min_iff.mp ht').1.not_ge
    (approx_sigma h hn ht₀ (hv.trans (v_mono (Approx.approx_bound h hn) ht₀ hS)))

end Sharp.Prices.Crossings
