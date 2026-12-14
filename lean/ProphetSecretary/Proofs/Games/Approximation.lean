module

public import ProphetSecretary.Proofs.Games.Prize
public import ProphetSecretary.Trials
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! conclusion.tex:10. Add prizes of height m^(1/4) before splitting the
augmented stream into m slots. The comparison only needs the upper bound
on online value and the lower bound on the benchmark from eq:jackpot. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Approximation
open Game.Prize

def height (m : ℕ) := (m:ℝ)^(1/4:ℝ)

theorem height_limit : Tendsto height atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop

theorem height_sq (m : ℕ) : height m ^ 2 = √m := by
  rw [height,sq,← Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num),
    Real.sqrt_eq_rpow]
  norm_num

theorem height_four (m : ℕ) : height m ^ 4 = (m:ℝ) := by
  rw [show 4 = 2*2 from rfl, pow_mul,height_sq,Real.sq_sqrt (Nat.cast_nonneg _)]

def budget (γ : ℝ) (m : ℕ) := Slots.error (height m) (γ+1/height m) m

theorem budget_limit (γ : ℝ) : Tendsto (budget γ) atTop (𝓝 0) := by
  have ht := (height_limit.const_div_atTop (1:ℝ)).const_add γ
  have h3 := (tendsto_pow_atTop (n:=3) (by decide)).comp height_limit
  have ht' := (((ht.const_mul Real.pi).div_const 2).div_atTop height_limit).add
    (((ht.pow 2).div_const 2).div_atTop h3)
  rw [add_zero] at ht'
  apply ht'.congr'
  filter_upwards [height_limit.eventually (eventually_gt_atTop 0)] with m hm
  simp only [budget,Slots.error,Function.comp_apply]
  rw [← height_sq, ← height_four m]
  field_simp

theorem ratios {d : ℝ} {ν : Law} (h : limiting d ν)
    (hs : ∀ (d B : ℝ) (ν : Law), d ∈ Icc 0 B → positiveMarks ν B →
      Slots.online_bound (restricted d 0 0) ν B) :
    Tendsto (fun m => secretary (approximant d ν m) / prophet (approximant d ν m))
      atTop (𝓝 c) := by
  obtain ⟨hd,⟨B,hν⟩,_,hr⟩ := h
  let R := restricted d ν 1
  let γ := ν.real univ
  have hp : 0 < R.P :=
    add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg (Game.M_nonneg R))
  have hv : 0 ≤ R.V := by
    change 0 ≤ (restricted d ν 1).V
    rw [hr]
    exact mul_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1/2) Finite.half_c) hp.le
  let lo (m : ℕ) := exp (-(1/height m))*R.P
  have low : Tendsto lo atTop (𝓝 R.P) := by
    have hu := (height_limit.const_div_atTop (1:ℝ)).neg
    simpa [lo, Function.comp_def] using
      (Real.continuous_exp.continuousAt.tendsto.comp hu).mul_const R.P
  have up : Tendsto (fun m => (R.V + budget γ m) / lo m) atTop (𝓝 c) := by
    have hl := ((budget_limit γ).const_add R.V).div low hp.ne'
    rw [add_zero, show R.V = c * R.P from hr,mul_div_cancel_right₀ c hp.ne'] at hl
    rw [show R.V = c * R.P from hr]
    exact hl
  have estimates : ∀ᶠ m : ℕ in atTop,
      c ≤ secretary (approximant d ν m) / prophet (approximant d ν m) ∧
      secretary (approximant d ν m) / prophet (approximant d ν m) ≤
        (R.V + budget γ m) / lo m := by
    filter_upwards [eventually_ge_atTop 1, height_limit.eventually (eventually_gt_atTop (max d B))]
      with m hm hlarge
    let H := height m
    let μ := ν + marks 1 H
    have hdh : d ∈ Icc 0 H := ⟨hd.le,(le_max_left d B).trans hlarge.le⟩
    have hpH : 0 < H := hd.trans_le hdh.2
    have hBH : B ≤ H := (le_max_right d B).trans hlarge.le
    have hμ : positiveMarks μ H := augmented hν hBH 1 hpH
    have hg : (restricted d ν 0).bounded H := Restricted.bounded hdh hν.1
      (hν.2.mono fun _ hx => ⟨hx.1.le,hx.2.trans hBH⟩) le_rfl
    have ht : μ.real univ = γ + 1/H := by
      have : IsFiniteMeasure ν := ⟨hν.1⟩
      have : IsFiniteMeasure (marks 1 H) := ⟨(marks_pos 1 hpH).1⟩
      unfold μ
      rw [measureReal_add_apply,marks_total zero_le_one hpH]
    have hlow : lo m ≤ prophet (approximant d ν m) := by
      change lo m ≤ prophet (Restricted.draws d μ m)
      rw [Restricted.prophet_eq hdh hμ hm]
      exact prophet_lower hg rfl zero_le_one hpH
    have hup : secretary (approximant d ν m) ≤ R.V + budget γ m := by
      have he := (abs_le.mp (Restricted.slot_bound hdh hμ hm (hs d H μ hdh hμ))).1
      rw [ht] at he
      have hl : (restricted d μ 0).V ≤ R.V := online_upper (J:=1) (G:=restricted d ν 0) hg rfl rfl zero_le_one hpH
      change secretary (Restricted.draws d μ m) ≤ R.V + Slots.error H (γ+1/H) m
      linarith only [he,hl]
    have hpos : 0 < lo m := mul_pos (exp_pos _) hp
    have hvld : Valid (approximant d ν m) :=
      ⟨Nat.succ_pos _,Restricted.offers hdh hμ hm,hpos.trans_le hlow⟩
    refine ⟨(Finite.c_le_psAt _ hvld.1).trans (Finite.psAt_le _ hvld), ?_⟩
    have hbn : 0 ≤ budget γ m := by
      have hγ : 0 ≤ γ := measureReal_nonneg
      change 0 ≤ Slots.error H (γ+1/H) m
      unfold Slots.error
      positivity
    exact div_le_div₀ (add_nonneg hv hbn) hup hpos hlow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
    (estimates.mono fun _ h => h.1) (estimates.mono fun _ h => h.2)


end Sharp.PS.Approximation
