module

public import ProphetSecretary.Trials
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.PS.First


/- The generating function of cap.tex:59–130 for any countable pending set.
Finite expected count makes the success probabilities summable. Only finitely
many can exceed one half, so the odds are summable as well. -/

variable {E : Normal} {S T : Set ℕ} {s t z u : ℝ} {i : ℕ}

theorem p_sum (h : E.G.finiteUnit) (hS : S ⊆ E.G.active) :
    Summable (fun i : S => E.pᵢ i) := by
  let f (i : ℕ) := if i ∈ E.G.active then (E.G.law i).restrict (Ioi 0) else (0 : Law)
  have hc : (E.G.ν + Measure.sum f) (Ioi 0) < ⊤ := h.2.2
  rw [add_apply,Measure.sum_apply _ measurableSet_Ioi] at hc
  have ha := ENNReal.summable_toReal (f := fun i => f i (Ioi 0))
    ((le_add_left le_rfl).trans_lt hc).ne
  refine (ha.subtype (fun i => i ∈ S)).congr ?_
  intro i
  simp [f,hS i.property, Normal.pᵢ, measureReal_def, Measure.restrict_apply measurableSet_Ioi]

theorem odds_nonneg (hi : E.pᵢ i < 1) : 0 ≤ E.odds i :=
  div_nonneg measureReal_nonneg (sub_nonneg.mpr hi.le)

theorem odds_sum (h : E.G.finiteUnit) (hS : S ⊆ E.G.active)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) :
    Summable (fun i : S => E.odds i) := by
  have hp := p_sum h hS
  apply Summable.of_norm_bounded_eventually (hp.mul_left 2)
  filter_upwards [hp.tendsto_cofinite_zero.eventually
    (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hi
  have hi' := (hl i i.property).1
  rw [Real.norm_of_nonneg (odds_nonneg hi'),Normal.odds,div_le_iff₀ (sub_pos.mpr hi')]
  nlinarith only [mul_nonneg (show 0 ≤ E.pᵢ i from measureReal_nonneg)
    (sub_nonneg.mpr hi.le)]

theorem odds_prod (h : E.G.finiteUnit) (hS : S ⊆ E.G.active)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) (_hz : z ∈ Icc (0:ℝ) 1) :
    Multipliable (fun i : S => 1 + E.odds i * z) :=
  Real.multipliable_one_add_of_summable ((odds_sum h hS hl).mul_right z)

theorem generating_omit (h : E.G.finiteUnit) (hS : S ⊆ E.G.active)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y)
    (hz : z ∈ Icc (0:ℝ) 1) (hi : i ∈ S) (s : ℝ) :
    E.generating S s z = (1 + E.odds i * z) * E.generating (S \ {i}) s z := by
  let f (j : ℕ) := 1 + E.odds j * z
  have hm : Multipliable ((S \ {i}).mulIndicator f) :=
    multipliable_subtype_iff_mulIndicator.mp
      (odds_prod h (S:=S \ {i}) (fun _ hj => hS hj.1) (fun j hj => hl j hj.1) hz)
  have he : S.mulIndicator f =
      fun j => (if j = i then f i else 1) * (S \ {i}).mulIndicator f j := by
    ext j
    by_cases hj : j = i
    · simp [hj,hi]
    · simp [Set.mulIndicator,hj]
  rw [Normal.generating,Normal.generating,tprod_subtype S f,tprod_subtype (S \ {i}) f,he,
    ((hasProd_ite_eq i (f i)).mul hm.hasProd).tprod_eq,mul_left_comm]


private theorem prod_lower (h : E.G.finiteUnit) (hS : S ⊆ E.G.active)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) (hz : z ∈ Icc (0:ℝ) 1) :
    1 ≤ ∏' i : S, (1 + E.odds i * z) := by
  apply ge_of_tendsto (odds_prod h hS hl hz).hasProd
  exact Eventually.of_forall fun _ => Finset.one_le_prod₀ fun i _ =>
    le_add_of_nonneg_right (mul_nonneg (odds_nonneg (hl _ i.property).1) hz.1)

theorem generating_mono (h : E.G.finiteUnit) (hS : S ⊆ E.G.active) (hs : s ∈ Ioc (0:ℝ) 1)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y)
    (hT : T ⊆ S) (ht : t ∈ Ioc 0 s) (hz : z ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc 0 z) :
    E.generating T t u ≤ E.generating S s z := by
  have hγ : 0 ≤ E.γ := measureReal_nonneg
  have hT' := hT.trans hS
  have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans hz.2⟩
  have hl' := fun i hi => hl i (hT hi)
  have he : exp (t*E.γ*u) ≤ exp (s*E.γ*z) :=
    Real.exp_le_exp.mpr (mul_le_mul (mul_le_mul_of_nonneg_right ht.2 hγ)
      hu.2 hu.1 (mul_nonneg hs.1.le hγ))
  refine mul_le_mul he ?_ (zero_le_one.trans (prod_lower h hT' hl' hu')) (exp_pos _).le
  let f (z : ℝ) (i : ℕ) := 1 + E.odds i * z
  have hm : Multipliable (S.mulIndicator (f z)) :=
    multipliable_subtype_iff_mulIndicator.mp (odds_prod h hS hl hz)
  have hn : Multipliable (T.mulIndicator (f u)) :=
    multipliable_subtype_iff_mulIndicator.mp (odds_prod h hT' hl' hu')
  rw [tprod_subtype T (f u),tprod_subtype S (f z)]
  apply le_of_tendsto_of_tendsto hn.hasProd hm.hasProd
  refine Eventually.of_forall fun _ => Finset.prod_le_prod₀ ?_ ?_
  · intro i _
    by_cases hi : i ∈ T
    · rw [mulIndicator_of_mem hi]
      exact add_nonneg zero_le_one (mul_nonneg (odds_nonneg (hl' i hi).1) hu.1)
    · rw [mulIndicator_of_notMem hi]
      exact zero_le_one
  · intro i _
    by_cases hi : i ∈ T
    · rw [mulIndicator_of_mem hi,mulIndicator_of_mem (hT hi)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu.2 (odds_nonneg (hl' i hi).1))
    · rw [mulIndicator_of_notMem hi]
      by_cases hj : i ∈ S
      · rw [mulIndicator_of_mem hj]
        exact le_add_of_nonneg_right (mul_nonneg (odds_nonneg (hl _ hj).1) hz.1)
      · rw [mulIndicator_of_notMem hj]

theorem generating_bounds (h : E.G.finiteUnit) (hS : S ⊆ E.G.active) (hs : s ∈ Ioc (0:ℝ) 1)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) (hz : z ∈ Icc (0:ℝ) 1) :
    1 ≤ E.generating S s z ∧ E.generating S s z ≤ E.generating S s 1 := by
  have he : 1 ≤ exp (s*E.γ*z) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg hs.1.le measureReal_nonneg) hz.1)
  exact ⟨one_le_mul_of_one_le_of_one_le he (prod_lower h hS hl hz),
    generating_mono h hS hs hl (Subset.refl _) ⟨hs.1,le_rfl⟩ ⟨zero_le_one,le_rfl⟩ hz⟩

theorem generating_integrable (h : E.G.finiteUnit) (hS : S ⊆ E.G.active) (hs : s ∈ Ioc (0:ℝ) 1)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) :
    IntervalIntegrable (E.generating S s) volume 0 1 := by
  apply MonotoneOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  intro u hu z hz huz
  exact generating_mono h hS hs hl (Subset.refl _) ⟨hs.1,le_rfl⟩ hz ⟨hu.1,huz⟩

theorem generating_integral_nonneg (h : E.G.finiteUnit) (hS : S ⊆ E.G.active) (hs : s ∈ Ioc (0:ℝ) 1)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) :
    0 ≤ ∫ z in (0:ℝ)..1, E.generating S s z :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hz =>
    zero_le_one.trans (generating_bounds h hS hs hl hz).1

theorem generating_integral_mono (h : E.G.finiteUnit) (hS : S ⊆ E.G.active) (hs : s ∈ Ioc (0:ℝ) 1)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y)
    (hT : T ⊆ S) (ht : t ∈ Ioc 0 s) :
    (∫ z in (0:ℝ)..1, E.generating T t z) ≤ ∫ z in (0:ℝ)..1, E.generating S s z :=
  intervalIntegral.integral_mono_on zero_le_one
    (generating_integrable h (hT.trans hS) ⟨ht.1,ht.2.trans hs.2⟩ (fun i hi => hl i (hT hi)))
    (generating_integrable h hS hs hl)
    (fun _ hz => generating_mono h hS hs hl hT ht hz ⟨hz.1,le_rfl⟩)


theorem coeff_bounds {b : ℝ} (hb : E.G.bounded b) (hi : i ∈ E.G.active)
    (hd : 0 ≤ E.d) (hl : E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) :
    E.odds i * (E.mean i-E.d) ∈ Icc 0 (E.odds i*b) := by
  by_cases hp : E.pᵢ i = 0
  · simp [Normal.odds,hp]
  have hp' : 0 < E.pᵢ i := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp)
  obtain ⟨ho,hu⟩ := hb.2.2.1 i hi
  let := ho.1
  have h₁ : E.d ≤ E.mean i := by
    have hh : (∫ y, (Ioi (0:ℝ)).indicator (fun _ => E.d) y ∂E.G.law i) ≤
        ∫ y, y ∂E.G.law i := by
      refine integral_mono_ae ((integrable_const _).indicator measurableSet_Ioi) ho.2.2 ?_
      filter_upwards [ho.2.1,hl.2] with y hy hy'
      by_cases hy₀ : 0 < y
      · rw [indicator_of_mem hy₀]
        exact hy'.resolve_left hy₀.ne'
      · rw [indicator_of_notMem hy₀]
        exact hy
    rw [integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,mul_comm] at hh
    exact (le_div_iff₀ hp').mpr hh
  have h₂ : E.mean i ≤ b := by
    have hh : (∫ y, y ∂E.G.law i) ≤ ∫ y, (Ioi (0:ℝ)).indicator (fun _ => b) y ∂E.G.law i := by
      refine integral_mono_ae ho.2.2 ((integrable_const _).indicator measurableSet_Ioi) ?_
      filter_upwards [hu] with y hy
      by_cases hy₀ : 0 < y
      · rw [indicator_of_mem hy₀]
        exact hy
      · rw [indicator_of_notMem hy₀]
        exact le_of_not_gt hy₀
    rw [integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,mul_comm] at hh
    exact (div_le_iff₀ hp').mpr hh
  exact ⟨mul_nonneg (odds_nonneg hl.1) (sub_nonneg.mpr h₁),
    mul_le_mul_of_nonneg_left ((sub_le_self _ hd).trans h₂) (odds_nonneg hl.1)⟩

theorem B_sum (h : E.G.finiteUnit) (hS : S ⊆ E.G.active) (hs : s ∈ Ioc (0:ℝ) 1)
    (hd : 0 ≤ E.d) (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) :
    Summable (fun i : S => E.odds i * (E.mean i-E.d) *
      (∫ z in (0:ℝ)..1, E.generating (S \ {i.val}) s z)) := by
  obtain ⟨b,hb⟩ := h.1.1
  refine Summable.of_nonneg_of_le ?_ ?_ (((odds_sum h hS hl).mul_right b).mul_right
    (∫ z in (0:ℝ)..1, E.generating S s z))
  · intro i
    exact mul_nonneg (coeff_bounds hb (hS i.property) hd (hl _ i.property)).1
      (generating_integral_nonneg h (fun _ hj => hS hj.1) hs (fun j hj => hl j hj.1))
  · intro i
    exact mul_le_mul (coeff_bounds hb (hS i.property) hd (hl _ i.property)).2
      (generating_integral_mono h hS hs hl sdiff_subset ⟨hs.1,le_rfl⟩)
      (generating_integral_nonneg h (fun _ hj => hS hj.1) hs (fun j hj => hl j hj.1))
      (mul_nonneg (odds_nonneg (hl _ i.property).1) hb.1)

theorem B_mono (h : E.G.finiteUnit) (hS : S ⊆ E.G.active) (hs : s ∈ Ioc (0:ℝ) 1)
    (hd : 0 ≤ E.d) (hν : ∀ᵐ y ∂E.G.ν, E.d ≤ y)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y)
    (hT : T ⊆ S) (ht : t ∈ Ioc 0 s) :
    E.B T t ≤ E.B S s := by
  obtain ⟨b,hb⟩ := h.1.1
  have hl' := fun i hi => hl i (hT hi)
  have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hs.2⟩
  have hx : 0 ≤ 1 + ∫ y, y-E.d ∂E.G.ν :=
    add_nonneg zero_le_one (integral_nonneg_of_ae (hν.mono fun _ hy => sub_nonneg.mpr hy))
  apply add_le_add
  · exact mul_le_mul (mul_le_mul_of_nonneg_left ht.2 hx) (generating_integral_mono h hS hs hl hT ht)
      (generating_integral_nonneg h (hT.trans hS) ht' hl') (mul_nonneg hx hs.1.le)
  · let e : T → S := fun i => ⟨i,hT i.property⟩
    refine Summable.tsum_le_tsum_of_inj e (fun _ _ he => Subtype.ext (congrArg (fun x : S => x.val) he))
      ?_ ?_ (B_sum h (hT.trans hS) ht' hd hl') (B_sum h hS hs hd hl)
    · intro i _
      exact mul_nonneg (coeff_bounds hb (hS i.property) hd (hl _ i.property)).1
        (generating_integral_nonneg h (fun _ hj => hS hj.1) hs (fun j hj => hl j hj.1))
    · intro i
      exact mul_le_mul_of_nonneg_left (generating_integral_mono h
        (S:=S \ {(e i).val}) (fun _ hj => hS hj.1) hs (fun j hj => hl j hj.1)
        (fun _ hj => ⟨hT hj.1,hj.2⟩) ht)
        (coeff_bounds hb (hS (hT i.property)) hd (hl' _ i.property)).1

end Sharp.PS.First
