module

public import ProphetSecretary.Proofs.IID.Recursion
public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID.Finite

variable {μ : Law} {d : ℝ}

/-- The tail function of the selected amount or of the prophet's maximum. -/
def exceed {α : Type} [MeasurableSpace α] (ν : Measure α) (g : α → ℝ) (z : ℝ) :=
  ν.real {w | z < g w}

theorem exceed_integrable {α : Type} [MeasurableSpace α] {ν : Measure α} {g : α → ℝ}
    (hi : Integrable g ν) (hn : 0 ≤ᵐ[ν] g) : IntegrableOn (exceed ν g) (Ioi 0) := by
  refine integrable_toReal_of_lintegral_ne_top (f:=fun z => ν {w | z < g w}) ?_ ?_
  · have hm : Antitone (fun z => ν {w | z < g w}) :=
      fun _ _ h => measure_mono fun _ h' => lt_of_le_of_lt h h'
    exact hm.measurable.aemeasurable
  · rw [← lintegral_eq_lintegral_meas_lt ν hn hi.aemeasurable]
    exact hi.lintegral_lt_top.ne

def tprob (μ : Law) (z : ℝ) := μ.real (Ioi z)

theorem tprob_anti (hμ : Offer μ) : Antitone (tprob μ) := by
  let := hμ.1
  exact fun _ _ h => measureReal_mono (Ioi_subset_Ioi h)

theorem tprob_unit (hμ : Offer μ) (z : ℝ) : tprob μ z ∈ Icc (0:ℝ) 1 := by
  let := hμ.1
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem exceed_top (μ : Law) [IsProbabilityMeasure μ] (b z : ℝ) (n : ℕ) :
    exceed (Measure.pi (fun _ : Fin n => μ)) (top b) z =
      if z < b then 1 else 1 - (1-tprob μ z)^n := by
  unfold exceed
  split_ifs with h
  · have he : {w : Fin n → ℝ | z < top b w} = univ := by
      exact eq_univ_of_forall fun w =>
        lt_of_lt_of_le h (le_csSup (((finite_range w).insert b).bddAbove) (mem_insert _ _))
    rw [he, probReal_univ]
  · have hb := le_of_not_gt h
    have he : {w : Fin n → ℝ | z < top b w} =
        (univ.pi (fun _ : Fin n => Iic z))ᶜ := by
      ext w
      simp only [mem_ofPred_eq, mem_compl_iff, Set.mem_pi, mem_univ, forall_true_left, mem_Iic,
        ← not_le, not_iff_not]
      constructor
      · intro hh i
        exact (le_csSup (((finite_range w).insert b).bddAbove)
          (show w i ∈ insert b (range w) from Or.inr ⟨i,rfl⟩)).trans hh
      · intro hh
        refine csSup_le (insert_nonempty _ _) ?_
        rintro _ (rfl | ⟨i,rfl⟩)
        · exact hb
        · exact hh i
    rw [he, probReal_compl_eq_one_sub (MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Iic))]
    rw [Measure.real, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow]
    have hp : μ.real (Iic z) = 1 - tprob μ z := by
      unfold tprob
      rw [← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi]
    rw [← hp]
    rfl

/-- Expected contribution of a draw admitted on an initial rank interval of length k.
Its intersection with the ranks above level z has length min(k, Pr(X > z)). -/
def cut (μ : Law) (k : ℝ) := ∫ z in Ioi (0:ℝ), min k (tprob μ z)

theorem cut_int (hμ : Offer μ) {k : ℝ} (hk : 0 ≤ k) :
    IntegrableOn (fun z => min k (tprob μ z)) (Ioi 0) := by
  have ht : IntegrableOn (tprob μ) (Ioi 0) := exceed_integrable hμ.2.2 hμ.2.1
  apply ht.mono' (measurable_const.inf (tprob_anti hμ).measurable).aestronglyMeasurable
  filter_upwards with z
  change ‖min k (tprob μ z)‖ ≤ tprob μ z
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min hk (tprob_unit hμ z).1)]
  exact min_le_right _ _

/- Finite-horizons.tex:106–113. We work with the same rank cutoffs directly
in the Bellman recursion. For each reward level z the payoff from admitting
the first k ranks and otherwise continuing at c has tail
min(k, Pr(X > z)) + (1-k)·1{z<c}. The maximum of X and c dominates this tail.
This integrates out the independent tie randomization in preliminaries.tex:26–43. -/
theorem cutoff_bound (hμ : Offer μ) {k c : ℝ} (hk : k ∈ Icc (0:ℝ) 1) (hc : 0 ≤ c) :
    cut μ k + (1-k)*c ≤ step μ c := by
  let := hμ.1
  let f := fun x : ℝ => max x c
  have hf : Integrable f μ := step_integrable hμ c
  have hn : 0 ≤ᵐ[μ] f := .of_forall fun _ => le_max_of_le_right hc
  have hδ : Integrable (fun _ : ℝ => c) μ := integrable_const _
  have hnδ : 0 ≤ᵐ[μ] (fun _ => c) := .of_forall fun _ => hc
  have hci : c = ∫ z in Ioi 0, exceed μ (fun _ => c) z := by
    simpa [exceed] using hδ.integral_eq_integral_meas_lt hnδ
  have hmi := cut_int hμ hk.1
  have hδi := exceed_integrable hδ hnδ
  have hs : step μ c = ∫ z in Ioi 0, exceed μ f z := hf.integral_eq_integral_meas_lt hn
  rw [hs, hci, cut, ← integral_const_mul, ← integral_add hmi (hδi.const_mul _)]
  refine integral_mono (hmi.add (hδi.const_mul _)) (exceed_integrable hf hn) ?_
  intro z
  simp only [exceed, f]
  by_cases hz : z < c
  · simp [lt_max_iff, hz]
    linarith [min_le_left k (tprob μ z)]
  · simp [lt_max_iff, hz]
    exact Or.inr le_rfl


/-- Three times the bound obtained by averaging over the position of the
constant, before substituting the rejection probabilities from the paper. -/
def avg (v p r s a b d : ℝ) :=
  (2+s)*a + ((1-v)*(1+r+s))*b + ((1-v)*(2-p-r)+(1-s))*d

theorem reject_bound (d y : ℝ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    (1-r)*d + r*y ≤ max d y := by
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left d y) (sub_nonneg.mpr hr.2),
    mul_le_mul_of_nonneg_left (le_max_right d y) hr.1]

/- The three rows in finite-horizons.tex:113–122, with r=r₁ and s=r₂.
Each rejection coin is integrated out by the inequality reject_bound. -/
theorem avg_le (hμ : Offer μ) (hd : 0 ≤ d) {v p r s : ℝ}
    (hv : v ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    avg v p r s (cut μ v) (cut μ p) d ≤ 3 * U μ d 2 := by
  have hv' := sub_nonneg.mpr hv.2
  have hu1 : 2*U μ d 1 = step μ d + max d (V μ 1) := by
    rw [U, U]
    push_cast
    ring
  have hu2 : 3*U μ d 2 = 2*step μ (U μ d 1) + max d (V μ 2) := by
    rw [U]
    push_cast
    ring
  have hv1 : cut μ p ≤ V μ 1 := by
    simpa [V] using cutoff_bound hμ hp (le_refl (0:ℝ))
  have hv2 : cut μ v + (1-v)*V μ 1 ≤ V μ 2 :=
    cutoff_bound hμ hv (step_nonneg _ (le_refl (0:ℝ)))
  rw [hu2]
  unfold avg
  have hr' := hr.1
  have hs' := hs.1
  linear_combination
    2 * cutoff_bound hμ hv (U_nonneg 1 hd μ) +
    (1-v) * cutoff_bound hμ hp hd +
    (1-v) * reject_bound d (V μ 1) hr +
    reject_bound d (V μ 2) hs +
    ((1-v)*(r+s)) * hv1 + s * hv2 - (1-v) * hu1

/-- Substitution of r₂ = w₂ = (3+2v)/4 and r₁ = v·r₂/(1-v).
Below d the probability of missing is (1-p)·r₂/3. Above d the
cumulative probability is 3t/2 - (t-1/2)₊, for t = Pr(X>z). -/
theorem avg_tail {p t : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (b : Prop)
    [Decidable b] (hb : b → p ≤ t) (hn : ¬b → t ≤ p) :
    let v := min p (1/2)
    let s := (3+2*v)/4
    let r := v/(1-v)*s
    3*(3/4)*(if b then 1 else 1-(1-t)^2) ≤
      avg v p r s (min v t) (min p t) (if b then 1 else 0) := by
  intro v s r
  have hv0 : 0 ≤ v := le_min hp.1 (by norm_num)
  have hv : v ≤ 1/2 := min_le_right _ _
  have hvp : v ≤ p := min_le_left _ _
  have hs : s = (3+2*v)/4 := rfl
  have hr : (1-v)*r = v*s := by
    have hv1 : 0 < 1-v := by linarith
    unfold r
    field_simp
  have hs0 : 0 ≤ s := by linarith
  by_cases h : b
  · rw [ite_eq_left h, ite_eq_left h, min_eq_left (hvp.trans (hb h)), min_eq_left (hb h)]
    unfold avg
    have hm : (1-p)*s ≤ 3/4 := by
      have h' := mul_le_mul_of_nonneg_right (sub_le_sub_left hvp 1) hs0
      nlinarith [congrArg (fun y => v*y) hs, sq_nonneg v]
    linear_combination hm + (1-p)*hr
  · rw [ite_eq_right h, ite_eq_right h, min_eq_right (hn h)]
    unfold avg
    rcases le_total t v with htv | hvt
    · rw [min_eq_right htv]
      linear_combination -t * hr - 2*t * hs + 9/4 * sq_nonneg t
    · rw [min_eq_left hvt]
      have hv' : v = t ∨ v = 1/2 := by
        rcases le_total p (1/2:ℝ) with h' | h'
        · left
          exact le_antisymm hvt ((hn h).trans (min_eq_left h').ge)
        · exact Or.inr (min_eq_right h')
      rcases hv' with hv' | hv'
      · rw [hv']
        rw [hv'] at hr hs
        linear_combination -t * hr - 2*t * hs + 9/4 * sq_nonneg t
      · rw [hv']
        rw [hv'] at hr hs
        linear_combination -t * hr - (t+1/2) * hs + 3/2 * sq_nonneg (1-t) + 3/4 * sq_nonneg t


theorem lower_two : 3/4 ≤ cn 2 := by
  apply lower_cn
  intro d hd μ hμ
  let := hμ.1
  let p := tprob μ d
  let v := min p (1/2)
  let s := (3+2*v)/4
  let r := v/(1-v)*s
  have hp : p ∈ Icc (0:ℝ) 1 := tprob_unit hμ d
  have hv : v ∈ Icc (0:ℝ) 1 := ⟨le_min hp.1 (by norm_num), (min_le_left _ _).trans hp.2⟩
  have hv' : v ≤ 1/2 := min_le_right _ _
  have hv0 := hv.1
  have hs : s ∈ Icc (0:ℝ) 1 := by unfold s; constructor <;> linarith
  have hr : r ∈ Icc (0:ℝ) 1 := by
    have hh : 0 < 1-v := by linarith
    have h' : v / (1-v) ≤ 1 := (div_le_iff₀ hh).mpr (by linarith)
    exact ⟨mul_nonneg (div_nonneg hv0 hh.le) hs.1,
      (mul_le_of_le_one_left hs.1 h').trans hs.2⟩
  have hf := top_integrable (X:=fun _ : Fin 2 => μ) (fun _ => hμ) d
  have hn : 0 ≤ᵐ[Measure.pi (fun _ : Fin 2 => μ)] (top d) :=
    .of_forall fun w => hd.trans <| le_csSup (((finite_range w).insert d).bddAbove) (mem_insert _ _)
  have hc : Integrable (fun _ : ℝ => d) μ := integrable_const _
  have hc0 : 0 ≤ᵐ[μ] (fun _ => d) := .of_forall fun _ => hd
  have he : (∫ z in Ioi 0, exceed μ (fun _ => d) z) = d := by
    simpa [exceed] using (hc.integral_eq_integral_meas_lt hc0).symm
  have hi := ((cut_int hμ hv.1).const_mul (2+s)).add
    ((cut_int hμ hp.1).const_mul ((1-v)*(1+r+s)))
  have hj := (exceed_integrable hc hc0).const_mul ((1-v)*(2-p-r)+(1-s))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3 by norm_num)
  refine le_trans ?_ (avg_le hμ hd hv hp hr hs)
  rw [← mul_assoc, P, hf.integral_eq_integral_meas_lt hn]
  unfold avg cut
  conv_rhs => rhs; rhs; rw [← he]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((cut_int hμ hv.1).const_mul _) ((cut_int hμ hp.1).const_mul _),
    ← integral_add _ hj]
  · refine integral_mono ((exceed_integrable hf hn).const_mul _) (hi.add hj) ?_
    intro z
    change 3 * (3/4) * exceed _ (top d) z ≤
      avg v p r s (min v (tprob μ z)) (min p (tprob μ z)) (exceed μ (fun _ => d) z)
    rw [exceed_top]
    have hδ : exceed μ (fun _ => d) z = if z < d then 1 else 0 := by
      unfold exceed
      split_ifs with h <;> simp [h]
    rw [hδ]
    exact avg_tail hp _ (fun h => tprob_anti hμ h.le) (fun h => tprob_anti hμ (le_of_not_gt h))
  · exact hi

end Sharp.IID.Finite

