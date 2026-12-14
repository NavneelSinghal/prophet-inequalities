module

public import ProphetSecretary.Proofs.Fixed.LogPlanStep
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed.LogPlan
open PS IID.Finite Game.Prize PS.Approximation


/- The slopes of the two finite value functions are bounded by one-step
gains at the endpoints. Passing to the limit before shrinking the interval
avoids any assumption about differentiability of the limiting values. -/

variable {μ ν : Law} {m i j : ℕ} {d B s t : ℝ}

def index (s : ℝ) (m : ℕ) := ⌊s*m⌋₊

theorem index_mono (hst : s ≤ t) (m : ℕ) : index s m ≤ index t m :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg _))

theorem index_le (hs : s ≤ 1) (m : ℕ) : index s m ≤ m :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hs)

theorem index_lim (hs : 0 ≤ s) : Tendsto (fun m => (index s m:ℝ)/m) atTop (𝓝 s) := by
  have hh := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (1:ℝ)
  have hl := hh.const_sub s
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hp : (0:ℝ) < m := by positivity
    rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    exact (sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one (s*m))).le
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact (div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr (Nat.floor_le (by positivity))

def used (ν : Law) (s : ℝ) (m : ℕ) := V (draw ν m) (index s m)
def pend (d : ℝ) (ν : Law) (s : ℝ) (m : ℕ) := U (draw ν m) d (index s m)
def W (μ : Law) (m : ℕ) (d : ℝ) (i : ℕ) := (((i:ℝ)+1)/m)*U μ d i

theorem mono_V (hμ : Offer μ) : Monotone (V μ) :=
  monotone_nat_of_le_succ (fun _ => le_step hμ _)

theorem W_step (hm : 1 ≤ m) (μ : Law) (d : ℝ) (i : ℕ) :
    m * (W μ m d (i+1)-W μ m d i) =
      (((i:ℝ)+1)/m)*(m*(step μ (U μ d i)-U μ d i)) + max d (V μ (i+1)) := by
  have hp : (0:ℝ) < m := by positivity
  simp only [W,Nat.cast_succ]
  field_simp
  linarith only [U_identity μ d i]

private theorem telescope (hm : 1 ≤ m) (hij : i ≤ j) (A : ℕ → ℝ) (l u : ℝ)
    (h : ∀ k, i ≤ k → k < j → l ≤ m*(A (k+1)-A k) ∧ m*(A (k+1)-A k) ≤ u) :
    (j/m-i/(m:ℝ))*l ≤ A j-A i ∧ A j-A i ≤ (j/m-i/(m:ℝ))*u := by
  have hp : (0:ℝ) < m := by positivity
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    obtain ⟨hl,hu⟩ := h j hij (Nat.lt_succ_self _)
    obtain ⟨hl',hu'⟩ := ih (fun k hik hkj => h k hik (Nat.lt_succ_of_lt hkj))
    rw [Nat.cast_succ]
    field_simp at hl' hu' ⊢
    constructor <;> linarith only [hl',hu',hl,hu]

def inc (μ : Law) (m : ℕ) (z : ℝ) := m*(step μ z-z)

theorem V_slope (hm : 1 ≤ m) (hμ : Offer μ) (hij : i ≤ j) :
    (j/m-i/(m:ℝ))*inc μ m (V μ j) ≤ V μ j-V μ i ∧
    V μ j-V μ i ≤ (j/m-i/(m:ℝ))*inc μ m (V μ i) := by
  apply telescope hm hij
  intro k hik hkj
  exact ⟨mul_le_mul_of_nonneg_left (step_anti hμ (mono_V hμ hkj.le)) (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left (step_anti hμ (mono_V hμ hik)) (Nat.cast_nonneg _)⟩

theorem W_slope (hm : 1 ≤ m) (hμ : Offer μ) (hij : i ≤ j) (d : ℝ) :
    (j/m-i/(m:ℝ))*(i/(m:ℝ)*inc μ m (U μ d j)+max d (V μ i)) ≤ W μ m d j-W μ m d i ∧
    W μ m d j-W μ m d i ≤ (j/m-i/(m:ℝ))*(j/(m:ℝ)*inc μ m (U μ d i)+max d (V μ j)) := by
  apply telescope hm hij
  intro k hik hkj
  have hn (z : ℝ) : 0 ≤ inc μ m z :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (le_step hμ _))
  have ha : Antitone (fun k => inc μ m (U μ d k)) :=
    fun _ _ h => mul_le_mul_of_nonneg_left (step_anti hμ (U_mono hμ d h)) (Nat.cast_nonneg _)
  have hl : (i:ℝ) ≤ k+1 := by exact_mod_cast Nat.le_succ_of_le hik
  have hu : (k:ℝ)+1 ≤ j := by exact_mod_cast hkj
  rw [W_step hm]
  exact ⟨add_le_add (mul_le_mul (div_le_div_of_nonneg_right hl (Nat.cast_nonneg m))
    (ha hkj.le) (hn _) (by positivity)) (max_le_max le_rfl (mono_V hμ (Nat.le_succ_of_le hik))),
    add_le_add (mul_le_mul (div_le_div_of_nonneg_right hu (Nat.cast_nonneg m))
    (ha hik) (hn _) (by positivity)) (max_le_max le_rfl (mono_V hμ hkj))⟩

def Bounds (f a b c : ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t →
    (t-s)*(a s*b t+c s) ≤ f t-f s ∧ f t-f s ≤ (t-s)*(a t*b s+c t)

theorem Bounds.deriv {f a b c : ℝ → ℝ} (h : Bounds f a b c) (hs : s ∈ Ioo (0:ℝ) 1)
    (ha : ContinuousAt a s) (hb : ContinuousAt b s) (hc : ContinuousAt c s) :
    HasDerivAt f (a s*b s+c s) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hi : Tendsto (fun t => min t s) (𝓝[≠] s) (𝓝 s) := by
    simpa using (show Tendsto id (𝓝[≠] s) (𝓝 s) from nhdsWithin_le_nhds).min (tendsto_const_nhds (x:=s))
  have hj : Tendsto (fun t => max t s) (𝓝[≠] s) (𝓝 s) := by
    simpa using (show Tendsto id (𝓝[≠] s) (𝓝 s) from nhdsWithin_le_nhds).max (tendsto_const_nhds (x:=s))
  have hl := ((ha.tendsto.comp hi).mul (hb.tendsto.comp hj)).add (hc.tendsto.comp hi)
  have hu := ((ha.tendsto.comp hj).mul (hb.tendsto.comp hi)).add (hc.tendsto.comp hj)
  have hx {i j : ℝ} (hli : i ∈ Ioo (0:ℝ) 1) (hlj : j ∈ Ioo (0:ℝ) 1) (hij : i < j) :
      a i*b j+c i ≤ slope f i j ∧ slope f i j ≤ a j*b i+c j := by
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hij),div_le_iff₀ (sub_pos.mpr hij),
      mul_comm _ (j-i),mul_comm _ (j-i)]
    exact h i (Ioo_subset_Icc_self hli) j (Ioo_subset_Icc_self hlj) hij.le
  have he : ∀ᶠ t in 𝓝[≠] s, a (min t s)*b (max t s)+c (min t s) ≤ slope f s t ∧
      slope f s t ≤ a (max t s)*b (min t s)+c (max t s) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs.1 hs.2),
      self_mem_nhdsWithin] with t ht ht'
    rcases lt_or_gt_of_ne (show t ≠ s from ht') with hl|hl
    · rw [min_eq_left hl.le,max_eq_right hl.le,slope_comm]
      exact hx ht hs hl
    · rw [min_eq_right hl.le,max_eq_left hl.le]
      exact hx hs ht hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)


structure Approx (d : ℝ) (ν : Law) (u v : ℝ → ℝ) : Prop where
  pending : ∀ s ∈ Icc (0:ℝ) 1, Tendsto (pend d ν s) atTop (𝓝 (u s))
  spent : ∀ s ∈ Icc (0:ℝ) 1, Tendsto (used ν s) atTop (𝓝 (v s))

variable {u v : ℝ → ℝ}

theorem Approx.used_bounds (h : Approx d ν u v) (hν : positiveMarks ν B) :
    Bounds v (fun _ => 1) (fun s => 1 + payoff ν (v s)) (fun _ => 0) := by
  intro s hs t ht hst
  simp only [one_mul,add_zero]
  have hi (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :=
    step_limit hν (h.spent r hr) ((draw_offer hν).mono fun _ hm => V_nonnegative hm _)
  have he := ((eventually_ge_atTop 1).and (draw_offer hν)).mono
    fun m hm => V_slope hm.1 hm.2 (index_mono hst m)
  have hc := (index_lim ht.1).sub (index_lim hs.1)
  have hv := (h.spent t ht).sub (h.spent s hs)
  exact ⟨le_of_tendsto_of_tendsto (hc.mul (hi t ht)) hv (he.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hv (hc.mul (hi s hs)) (he.mono fun _ h => h.2)⟩

theorem Approx.pending_bounds (h : Approx d ν u v) (hν : positiveMarks ν B) (hd : 0 ≤ d) :
    Bounds (fun s => s*u s) id (fun s => 1 + payoff ν (u s)) (fun s => max d (v s)) := by
  intro s hs t ht hst
  have hi (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :=
    step_limit hν (h.pending r hr) (Eventually.of_forall fun _ => U_nonneg _ hd _)
  have hj (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) := (tendsto_const_nhds (x:=d)).max (h.spent r hr)
  have he := ((eventually_ge_atTop 1).and (draw_offer hν)).mono
    fun m hm => W_slope hm.1 hm.2 (index_mono hst m) d
  have hc := (index_lim ht.1).sub (index_lim hs.1)
  have hw (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      Tendsto (fun m => W (draw ν m) m d (index r m)) atTop (𝓝 (r*u r)) := by
    have hh := (index_lim hr.1).add
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (1:ℝ))
    rw [add_zero] at hh
    simp only [W,add_div]
    exact hh.mul (h.pending r hr)
  have hv := (hw t ht).sub (hw s hs)
  exact ⟨le_of_tendsto_of_tendsto (hc.mul (((index_lim hs.1).mul (hi t ht)).add (hj s hs)))
    hv (he.mono fun _ h => h.1), le_of_tendsto_of_tendsto hv
    (hc.mul (((index_lim ht.1).mul (hi s hs)).add (hj t ht))) (he.mono fun _ h => h.2)⟩

end Sharp.Fixed.LogPlan
