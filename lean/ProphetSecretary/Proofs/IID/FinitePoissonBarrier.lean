module

public import ProphetSecretary.Proofs.IID.FinitePoissonSurvival
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal

namespace Sharp.IID.FinitePoisson
open Sharp.IID.Finite
open scoped Ranked

/-- A point at which the finite comparison fails would give a negative minimum
on a compact set of times and average rival survival probabilities. At an
interior time it suffices to find *one* admissible direction of descent. -/
theorem backward_minimum {R T : ℝ} (hT : T ∈ Ico (0:ℝ) 1) {D : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (fun q : ℝ × ℝ => D q.1 ((1-q.1)*q.2)) (Icc 0 T ×ˢ Icc R 1))
    (h0 : ∀ p ∈ Icc R 1, 0 ≤ D 0 p)
    (hd : ∀ s ∈ Ioo (0:ℝ) 1, ∀ p ∈ Icc R 1, ∃ r ∈ Icc R 1,
      ∃ l ≤ 0, HasDerivAt (fun t => D (s-t) ((1-s)*p+t*r)) l 0)
    {p : ℝ} (hp : p ∈ Icc R 1) : 0 ≤ D T ((1-T)*p) := by
  by_contra! h
  let ε := -D T ((1-T)*p)/2
  have he : 0 < ε := half_pos (neg_pos.mpr h)
  let A := Icc (0:ℝ) T ×ˢ Icc R 1
  let g := fun q : ℝ × ℝ => D q.1 ((1-q.1)*q.2) + ε*q.1
  have hm : (T,p) ∈ A := ⟨⟨hT.1,le_rfl⟩,hp⟩
  have ht : g (T,p) < 0 := by
    have := mul_le_of_le_one_right he.le hT.2.le
    change D T ((1-T)*p) + ε*T < 0
    unfold ε at *
    linarith
  obtain ⟨⟨s,a⟩,⟨hs,ha⟩,hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨_,hm⟩ (show ContinuousOn g A from hc.add (by fun_prop))
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne hs.1 ?_
    intro heq
    subst s
    have hneg := (isMinOn_iff.mp hmin _ hm).trans_lt ht
    simpa [g] using (h0 _ ha).not_gt (by simpa [g] using hneg)
  have hs1 := lt_of_le_of_lt (show s ≤ T from hs.2) hT.2
  obtain ⟨r,hr,l,hl,hder⟩ := hd s ⟨hs0,hs1⟩ a ha
  have hm' : 0 ≤ l + ε*(-1) := by
    have hε := ((hasDerivAt_id' (0:ℝ)).const_sub s).const_mul ε
    apply ge_of_tendsto (hder.add hε).tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds hs0)] with t ht ht'
    have htn : 0 < t := ht
    have hz : 0 < 1-(s-t) := by linarith
    let q := ((1-s)*a+t*r)/(1-(s-t))
    have hq : (s-t,q) ∈ A := by
      refine ⟨⟨sub_nonneg.mpr (le_of_lt ht'),(sub_le_self _ htn.le).trans hs.2⟩,
        (le_div_iff₀ hz).mpr ?_, (div_le_iff₀ hz).mpr ?_⟩
      · nlinarith [mul_le_mul_of_nonneg_left (show R ≤ a from ha.1) (sub_pos.mpr hs1).le,
          mul_le_mul_of_nonneg_left hr.1 htn.le]
      · nlinarith [mul_le_mul_of_nonneg_left (show a ≤ 1 from ha.2) (sub_pos.mpr hs1).le,
          mul_le_mul_of_nonneg_left hr.2 htn.le]
    have hg := isMinOn_iff.mp hmin _ hq
    change D s ((1-s)*a) + ε*s ≤ D (s-t) ((1-(s-t))*q) + ε*(s-t) at hg
    unfold q at hg
    rw [mul_div_cancel₀ _ hz.ne'] at hg
    simp only [zero_add,Pi.add_apply,sub_zero,zero_mul,add_zero,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr htn.le) (sub_nonneg.mpr hg)
  linarith


variable {n : ℕ} {R : ℝ} {F : ℝ → ℝ → ℝ} {X X' : ℝ → ℝ}

/-- The bound on the derivative along the direction corresponding to an
acceptance cutoff b. The variables are remaining time and rival survival mass. -/
def Comparison (n : ℕ) (R : ℝ) (F : ℝ → ℝ → ℝ) (X X' : ℝ → ℝ) : Prop :=
  ∀ s ∈ Ioo (0:ℝ) 1, ∀ p ∈ Icc (w n R) 1, ∃ b ∈ Icc 0 R,
    ∃ l ≤ -surv n s ((1-s)*p)*(X' s + b*X s),
      HasDerivAt (fun t => F (s-t) ((1-s)*p+t*w n b)) l 0

theorem barrier (hn : 2 ≤ n) (hF : Continuous (Function.uncurry F))
    (hf : ∀ p ∈ Icc (w n R) 1, 0 ≤ F 0 p) (hX : X 0 = 0)
    (hx : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt X (X' s) (Icc 0 1) s)
    (hp : ∀ s ∈ Ioo (0:ℝ) 1, 0 ≤ X s) (hd : Comparison n R F X X')
    {T p : ℝ} (hT : T ∈ Ico (0:ℝ) 1) (hq : p ∈ Icc (w n R) 1) :
    surv n T ((1-T)*p)*X T ≤ F T ((1-T)*p) := by
  apply sub_nonneg.mp
  apply backward_minimum (D := fun s z => F s z - surv n s z * X s) hT _ _ _ hq
  · have hcont : ContinuousOn X (Icc 0 1) := fun s hs => (hx s hs).continuousWithinAt
    have hc : ContinuousOn (fun q : ℝ × ℝ => surv n q.1 ((1-q.1)*q.2))
        (Icc 0 T ×ˢ Icc (w n R) 1) := by
      have hl : ContinuousOn (fun q : ℝ × ℝ => log q.2) (Icc 0 T ×ˢ Icc (w n R) 1) :=
        continuous_snd.continuousOn.log (fun q h =>
          ((w_pos n R).trans_le h.2.1).ne')
      refine ContinuousOn.congr (f := fun q : ℝ × ℝ =>
        exp (((n:ℝ)-1)*(1-q.1)*log q.2)) ?_
        (fun q h => surv_eq n (h.1.2.trans_lt hT.2) _)
      exact ContinuousOn.rexp (ContinuousOn.mul (by fun_prop) hl)
    exact (hF.comp (show Continuous (fun q : ℝ × ℝ => (q.1,(1-q.1)*q.2)) by
      fun_prop)).continuousOn.sub (hc.mul (hcont.comp continuous_fst.continuousOn
        (fun q h => ⟨h.1.1,h.1.2.trans hT.2.le⟩)))
  · intro p hp
    simpa [hX] using hf p hp
  · intro s hs p hq
    have hp' := (w_pos n R).trans_le hq.1
    obtain ⟨b,hb,l,hl,hder⟩ := hd s hs p hq
    have hsx := (hx s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hX' : HasDerivAt (fun t => X (s-t)) (X' s*(-1)) 0 := by
      have h := (hasDerivAt_id' (0:ℝ)).const_sub s
      exact HasDerivAt.comp 0 (h₂ := X) (by simpa using hsx) h
    have h := hder.sub ((surv_deriv n hs.2 hp' (w n b)).mul hX')
    refine ⟨_,w_mem hn hb,_,?_,h⟩
    simp only [sub_zero,zero_mul,add_zero]
    have hslope := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (surv_slope hn hp' b)
        (show 0 ≤ surv n s ((1-s)*p) from (exp_pos _).le)) (hp s hs)
    linarith only [hl,hslope]

end Sharp.IID.FinitePoisson
