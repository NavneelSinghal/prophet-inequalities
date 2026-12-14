module

public import ProphetSecretary.Proofs.Windows.Comparison

/-! Simultaneous monotone iteration for win:exist. We extend the score
equations to all real arguments by clamping the score to [0,1]. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Length
open Percentile

def cap (g : ℝ) := g / (1-g)
def clamp (x : ℝ) := max 0 (min 1 x)

lemma cap_nonneg {g : ℝ} (hg : g ∈ Ioo (0:ℝ) 1) : 0 ≤ cap g :=
  div_nonneg hg.1.le (sub_nonneg.mpr hg.2.le)

lemma clamp_eq {x : ℝ} (hx : x ∈ unit) : clamp x = x := by
  rw [clamp, min_eq_right hx.2, max_eq_right hx.1]

lemma clamp_mono : Monotone clamp := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

variable {n : ℕ} {A : System n}

structure Regular (A : System n) : Prop where
  hg : A.g ∈ Ioo 0 1
  bound : Bounded A (cap A.g)
  pos : ∀ i, 0 < A.B i 0
  lower : 1 - A.g ≤ A.S 0

namespace Regular
variable (h : Regular A)
include h

lemma others_bound (i : Fin n) {v : ℝ} (hv : 0 ≤ v) :
    A.others i v ∈ Icc (1-A.g) 1 := by
  have hb (j : Fin n) := (h.pos j).le.trans (h.bound.B_mono j hv)
  constructor
  · have hs : A.S 0 ≤ A.S v :=
      Finset.prod_le_prod₀ (fun j _ => (h.pos j).le) (fun j _ => h.bound.B_mono j hv)
    refine h.lower.trans (hs.trans ?_)
    unfold System.S System.others
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (Finset.prod_nonneg (fun j _ => hb j)) (B_le_one A i v)
  · exact Finset.prod_le_one₀ (fun j _ => hb j) (fun j _ => B_le_one A j v)

lemma primitive_bounds (i : Fin n) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    primitive A i y - primitive A i x ∈ Icc ((y-x)*(1-A.g)) (y-x) := by
  have hi := (h.bound.others_cont i).intervalIntegrable (μ := volume)
  unfold primitive
  rw [intervalIntegral.integral_interval_sub_left (hi 0 y) (hi 0 x)]
  constructor
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hxy intervalIntegrable_const (hi x y)
        (fun v hv => (h.others_bound i (hx.trans hv.1)).1)
  · simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using
      intervalIntegral.integral_mono_on hxy (hi x y) intervalIntegrable_const
        (fun v hv => (h.others_bound i (hx.trans hv.1)).2)

lemma strict (i : Fin n) : StrictMonoOn (primitive A i) (Ici 0) := by
  intro x hx y _ hxy
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (sub_pos.mpr hxy) (sub_pos.mpr h.hg.2))
    (h.primitive_bounds i hx hxy.le).1)

lemma inverse (i : Fin n) (x : ℝ) :
    ∃ s ∈ Icc 0 (cap A.g), primitive A i s = A.g * clamp x := by
  have hc : Continuous (primitive A i) :=
    intervalIntegral.continuous_primitive (h.bound.others_cont i).intervalIntegrable _
  apply intermediate_value_Icc (cap_nonneg h.hg) hc.continuousOn
  have h0 : primitive A i 0 = 0 := by simp [primitive]
  have h1 := (h.primitive_bounds i le_rfl (cap_nonneg h.hg)).1
  rw [h0, sub_zero, sub_zero, cap, div_mul_cancel₀ _ (sub_pos.mpr h.hg.2).ne'] at h1
  rw [h0]
  exact ⟨mul_nonneg h.hg.1.le (le_max_left _ _),
    (mul_le_of_le_one_right h.hg.1.le (max_le zero_le_one (min_le_left _ _))).trans h1⟩

lemma inverse_continuous (i : Fin n) (d : Fn) (hd : ∀ x, 0 ≤ d x)
    (he : ∀ x ∈ unit, primitive A i (d x) = A.g*x) : ContinuousOn d unit := by
  apply (LipschitzOnWith.of_le_add_mul ⟨cap A.g, cap_nonneg h.hg⟩ _).continuousOn
  intro x hx y hy
  change d x ≤ d y + cap A.g * dist x y
  rw [Real.dist_eq, ← sub_le_iff_le_add']
  rcases le_total (d x) (d y) with hxy | hxy
  · exact (sub_nonpos.mpr hxy).trans (mul_nonneg (cap_nonneg h.hg) (abs_nonneg _))
  have hs := (h.primitive_bounds i (hd y) hxy).1
  rw [he x hx, he y hy, ← mul_sub] at hs
  rw [cap, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr h.hg.2)]
  exact hs.trans (mul_le_mul_of_nonneg_left (le_abs_self _) h.hg.1.le)

end Regular

variable {X : Family n} {g : ℝ}

structure Stage (X : Family n) (g : ℝ) where
  d : Fin n → Fn
  range : ∀ i x, d i x ∈ Icc 0 (cap g)
  mono : ∀ i, Monotone (d i)
  reg : Regular ⟨X, g, d⟩
  short : ∀ i x, primitive ⟨X, g, d⟩ i (d i x) ≤ g * clamp x

namespace Stage

def initial (X : Family n) (g : ℝ) (hg : g ∈ Ioo 0 1) : Stage X g where
  d := fun _ _ => 0
  range := fun _ _ => ⟨le_rfl, cap_nonneg hg⟩
  mono := fun _ => monotone_const
  reg := by
    refine ⟨hg, ⟨fun _ => measurable_const, fun _ _ => ⟨le_rfl, cap_nonneg hg⟩⟩, ?_, ?_⟩
    · simp [System.B, pos]
    · simpa [System.S, System.B, pos] using hg.1.le
  short := by
    intro i x
    simpa [primitive] using mul_nonneg hg.1.le (show 0 ≤ clamp x from le_max_left _ _)

abbrev sys (s : Stage X g) : System n := ⟨X, g, s.d⟩

variable (hn : 0 < n) (hX : ∀ i, Offer (X i))
include hn hX

lemma advance (s : Stage X g) :
    ∃ r : Stage X g, (∀ i x, s.d i x ≤ r.d i x) ∧
      ∀ i x, primitive s.sys i (r.d i x) = g * clamp x := by
  have hs : Regular s.sys := s.reg
  choose d hb he using hs.inverse
  let A : System n := ⟨X, g, d⟩
  have hg : g ∈ Ioo 0 1 := hs.hg
  have mono (i : Fin n) : Monotone (d i) := by
    intro x y hxy
    apply (hs.strict i).le_iff_le (hb i x).1 (hb i y).1 |>.mp
    rw [he, he]
    exact mul_le_mul_of_nonneg_left (clamp_mono hxy) hg.1.le
  have longer (i : Fin n) (x : ℝ) : s.d i x ≤ d i x := by
    apply (hs.strict i).le_iff_le (s.range i x).1 (hb i x).1 |>.mp
    rw [he]
    exact s.short i x
  have hA : Bounded A (cap g) :=
    ⟨fun i => (mono i).measurable.comp (Key.meas_score A hX i), fun i _ => hb i _⟩
  have eq (i : Fin n) (x : ℝ) (hx : x ∈ unit) :
      primitive s.sys i (A.length i x) = A.g * x := by
    simpa only [clamp_eq hx] using he i x
  have hlong : ∀ i u, s.sys.length i (s.sys.Q i u) ≤ A.length i (A.Q i u) :=
    fun i u => longer i (A.Q i u)
  obtain ⟨hp, hl⟩ := positive hn hX hg.2 (cap_nonneg hg) hA hs.bound eq hlong hs.pos
  refine ⟨⟨d, hb, mono, ⟨hg, hA, hp, hl⟩, ?_⟩, longer, he⟩
  intro i x
  refine le_trans ?_ (he i x).le
  apply intervalIntegral.integral_mono_on (hb i x).1
    ((hA.others_cont i).intervalIntegrable _ _) ((hs.bound.others_cont i).intervalIntegrable _ _)
  exact fun v hv => others_compare hA hs.bound hlong i v
    (fun j => (hp j).le.trans (hA.B_mono j hv.1))

end Stage
end Sharp.Windows.Length
