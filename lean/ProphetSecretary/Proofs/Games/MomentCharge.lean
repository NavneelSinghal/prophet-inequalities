module

public import ProphetSecretary.Proofs.Games.MomentVarianceData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Regularity of the trial contributions in cap.tex, lines 497–548.
At finite resolution the continuous weight min(1,n(x−v)₊) approximates
acceptance from below. Both this reward and the jump vanish for a zero mark
at a nonnegative price, so rounding and removal agree for stream marks. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Moment
open Game
variable {G : Game} {B h u v x : ℝ} {μ : Law} {j : ℕ}

namespace Charge

theorem marks_facts (hg : Flow.regular G B) (hj : j ∈ G.indices) :
    IsFiniteMeasure (G.marks j) ∧ ∀ᵐ x ∂G.marks j, 0 ≤ x := by
  cases j with
  | zero =>
    exact ⟨⟨hg.2.2.2.1⟩,hg.2.2.2.2.mono fun _ hx => hx.1.le⟩
  | succ i =>
    have hi : i ∈ G.active := by simpa [indices] using hj
    have ho := (hg.1.2.2.1 i hi).1
    have := ho.1
    exact ⟨inferInstanceAs (IsFiniteMeasure (G.law i)), ho.2.1⟩

theorem saved_mem (hh : 0 ≤ h) (hx : 0 ≤ x) : saved h x ∈ Icc 0 (h^2) := by
  have hp : 0 ≤ pos (h-x) := le_max_right _ _
  have hu : pos (h-x) ≤ h := max_le (sub_le_self _ hx) hh
  exact ⟨sub_nonneg.mpr (pow_le_pow_left₀ hp hu _), sub_le_self _ (sq_nonneg _)⟩

def reward (h : ℝ) (n : ℕ) (v x : ℝ) := min 1 ((n:ℝ) * pos (x-v)) * saved h x

theorem reward_mem (hh : 0 ≤ h) (n : ℕ) (v : ℝ) (hx : 0 ≤ x) :
    reward h n v x ∈ Icc 0 (h^2) := by
  have hs := saved_mem hh hx
  exact ⟨mul_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))) hs.1,
    (mul_le_of_le_one_left hs.1 (min_le_left _ _)).trans hs.2⟩

theorem drop_bounds (h x : ℝ) (hu : u ≤ v) :
    drop h v x ∈ Icc 0 (pos (h-u)) :=
  ⟨le_max_right _ _,max_le_max (sub_le_sub (min_le_right _ _) hu) le_rfl⟩

theorem stream_bound (h x : ℝ) (hu : u ≤ v) :
    ‖drop h v x ^ 2‖ ≤ pos (h-u)^2 := by
  rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (drop_bounds h x hu).1 (drop_bounds h x hu).2 _

def difference (h v : ℝ) (p : ℝ × ℝ) := pos (drop h v p.1 - drop h v p.2)^2

theorem diff_bound (h : ℝ) (p : ℝ × ℝ) (hu : u ≤ v) :
    ‖difference h v p‖ ≤ pos (h-u)^2 := by
  rw [difference,norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (le_max_right _ _)
  exact max_le ((sub_le_self _ (drop_bounds h p.2 hu).1).trans (drop_bounds h p.1 hu).2)
    (le_max_right _ _)

theorem label_as_prod [IsFiniteMeasure μ] (h v : ℝ) :
    labelJump μ h v = ∫ p, difference h v p ∂μ.prod μ := by
  have hm : Continuous (difference h v) := by unfold difference drop pos; fun_prop
  exact (integral_prod (difference h v) (.of_bound hm.aestronglyMeasurable _
    (.of_forall fun p => diff_bound h p (le_refl v)))).symm

theorem jump_bound (hg : Flow.regular G B) (hh : 0 ≤ h) (hj : j ∈ G.indices) (hv : 0 ≤ v) :
    |jumps G h j v| ≤ h^2 * (G.marks j).real univ := by
  have he : pos (h-0) = h := by rw [sub_zero,pos,max_eq_left hh]
  rw [← norm_eq_abs]
  cases j with
  | zero =>
    have : IsFiniteMeasure G.ν := ⟨hg.2.2.2.1⟩
    apply norm_integral_le_of_norm_le_const
    exact .of_forall fun x => by simpa only [he] using stream_bound h x hv
  | succ i =>
    have hi : i ∈ G.active := by simpa [indices] using hj
    have := (hg.1.2.2.1 i hi).1.1
    rw [jumps,label_as_prod]
    simpa only [he,marks,probReal_univ] using
      norm_integral_le_of_norm_le_const (μ := (G.law i).prod (G.law i))
        (.of_forall fun p => diff_bound h p hv)

theorem ramp_bound [IsFiniteMeasure μ] (hh : 0 ≤ h) (n : ℕ) (v : ℝ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ x) : |ramp μ h n v| ≤ h^2 * μ.real univ := by
  rw [← norm_eq_abs]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [hn] with x hx
  change ‖reward h n v x‖ ≤ h^2
  rw [norm_eq_abs,abs_of_nonneg (reward_mem hh n v hx).1]
  exact (reward_mem hh n v hx).2

end Charge
open Charge

theorem charge_nonneg (hg : Flow.regular G B) (hh : 0 ≤ h) (n : ℕ)
    (hj : j ∈ G.indices) (v : ℝ) : 0 ≤ charge G h n j v := by
  apply add_nonneg
  · cases j with
    | zero => exact integral_nonneg fun _ => sq_nonneg _
    | succ i => exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  · exact integral_nonneg_of_ae ((marks_facts hg hj).2.mono fun _ hx => (reward_mem hh n v hx).1)

theorem charge_bound (hg : Flow.regular G B) (hh : 0 ≤ h) (n : ℕ)
    (hj : j ∈ G.indices) (v : ℝ) (hv : 0 ≤ v) :
    |charge G h n j v| ≤ 2*h^2*(G.marks j).real univ := by
  obtain ⟨hf,hn⟩ := marks_facts hg hj
  exact (abs_add_le _ _).trans ((add_le_add (jump_bound hg hh hj hv)
    (ramp_bound hh n v hn)).trans_eq (by ring))

namespace Charge

theorem limit {α : Type} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ]
    {f : ℝ → α → ℝ} (hm : ∀ a, Measurable (f a)) (hc : ∀ x, Continuous (fun a => f a x))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 v))
    {r : ℕ → α → α} (hr : ∀ m, Measurable (r m))
    (hr' : ∀ᵐ x ∂ρ, ∀ᶠ m in atTop, r m x = x)
    {C : ℝ} (hb : ∀ m, ∀ᵐ x ∂ρ, ‖f (a m) (r m x)‖ ≤ C) :
    Tendsto (fun m => ∫ x, f (a m) (r m x) ∂ρ) atTop (𝓝 (∫ x, f v x ∂ρ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun m => ((hm _).comp (hr m)).aestronglyMeasurable) (integrable_const _) hb ?_
  filter_upwards [hr'] with x hx
  refine ((hc x).continuousAt.tendsto.comp ha).congr' ?_
  filter_upwards [hx] with m he
  simp only [Function.comp_apply,he]

theorem stream_limit [IsFiniteMeasure μ] {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 v))
    {r : ℕ → ℝ → ℝ} (hr : ∀ m, Measurable (r m))
    (hr' : ∀ᵐ x ∂μ, ∀ᶠ m in atTop, r m x = x) (h : ℝ) :
    Tendsto (fun m => ∫ x, drop h (a m) (r m x)^2 ∂μ) atTop (𝓝 (streamJump μ h v)) := by
  obtain ⟨l,hl⟩ := ha.bddBelow_range
  refine limit (f := fun b x => drop h b x^2) (C := pos (h-l)^2)
    (fun _ => ?_) (fun _ => ?_) ha hr hr' ?_
  · unfold drop pos; fun_prop
  · unfold drop pos; fun_prop
  · exact fun m => .of_forall fun x => stream_bound h _ (hl ⟨m,rfl⟩)

theorem label_limit [IsFiniteMeasure μ] {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 v))
    {r : ℕ → (ℝ × ℝ) → (ℝ × ℝ)} (hr : ∀ m, Measurable (r m))
    (hr' : ∀ᵐ p ∂μ.prod μ, ∀ᶠ m in atTop, r m p = p) (h : ℝ) :
    Tendsto (fun m => ∫ p, difference h (a m) (r m p) ∂μ.prod μ) atTop
      (𝓝 (labelJump μ h v)) := by
  obtain ⟨l,hl⟩ := ha.bddBelow_range
  rw [label_as_prod]
  refine limit (f := difference h) (C := pos (h-l)^2)
    (fun _ => ?_) (fun _ => ?_) ha hr hr' ?_
  · unfold difference drop pos; fun_prop
  · unfold difference drop pos; fun_prop
  · exact fun m => .of_forall fun p => diff_bound h _ (hl ⟨m,rfl⟩)

theorem reward_limit [IsFiniteMeasure μ] (hh : 0 ≤ h) (n : ℕ)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 v))
    {r : ℕ → ℝ → ℝ} (hr : ∀ m, Measurable (r m))
    (hr' : ∀ᵐ x ∂μ, ∀ᶠ m in atTop, r m x = x)
    (hn : ∀ m, ∀ᵐ x ∂μ, 0 ≤ r m x) :
    Tendsto (fun m => ∫ x, reward h n (a m) (r m x) ∂μ) atTop (𝓝 (ramp μ h n v)) := by
  refine limit (f := reward h n) (C := h^2)
    (fun _ => ?_) (fun _ => ?_) ha hr hr' ?_
  · unfold reward saved pos; fun_prop
  · unfold reward saved pos; fun_prop
  · intro m
    filter_upwards [hn m] with x hx
    rw [norm_eq_abs,abs_of_nonneg (reward_mem hh n (a m) hx).1]
    exact (reward_mem hh n (a m) hx).2

end Charge

theorem jumps_cont (hg : Flow.regular G B) (h : ℝ) (hj : j ∈ G.indices) :
    Continuous (jumps G h j) := by
  rw [continuous_iff_seqContinuous]
  intro a v ha
  cases j with
  | zero =>
    have : IsFiniteMeasure G.ν := ⟨hg.2.2.2.1⟩
    exact stream_limit (μ := G.ν) ha (fun _ => measurable_id)
      (.of_forall fun _ => .of_forall fun _ => rfl) h
  | succ i =>
    have hi : i ∈ G.active := by simpa [indices] using hj
    have := (hg.1.2.2.1 i hi).1.1
    change Tendsto (fun m => labelJump (G.law i) h (a m)) _ _
    simp_rw [label_as_prod]
    exact label_limit (μ := G.law i) ha (fun _ => measurable_id)
      (.of_forall fun _ => .of_forall fun _ => rfl) h

theorem ramp_cont (hg : Flow.regular G B) (hh : 0 ≤ h) (n : ℕ) (hj : j ∈ G.indices) :
    Continuous (ramp (G.marks j) h n) := by
  obtain ⟨hf,hn⟩ := marks_facts hg hj
  rw [continuous_iff_seqContinuous]
  intro a v ha
  exact reward_limit hh n ha (fun _ => measurable_id)
    (.of_forall fun _ => .of_forall fun _ => rfl) (fun _ => hn)

theorem charge_cont (hg : Flow.regular G B) (hh : 0 ≤ h) (n : ℕ) (hj : j ∈ G.indices) :
    Continuous (charge G h n j) :=
  (jumps_cont hg h hj).add (ramp_cont hg hh n hj)

end Sharp.PS.Moment
