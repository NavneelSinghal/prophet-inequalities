module

public import ProphetSecretary.Proofs.IID.LPDiscrete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! iid/finite-horizons.tex, “Rational linear programs and algebraicity”.
Mean-preserving rounding of the approximating lists to the fixed number of knots. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID.Finite

variable {μ : Law} {d a : ℝ} {K n : ℕ} {y : Fin K → ℝ}

namespace Discrete
variable {ι : Type} [Fintype ι] {q : Params ι} {r : ι → ℝ}

def clamp (z : ℝ) := min 1 (max 0 z)

/-- Randomized rounding of one point to its adjacent knots. The weights
give the same update at each knot and a larger update elsewhere. -/
theorem round_one (hr : r ∈ Icc 0 1) (h0 : 0 ∈ range r) (h1 : 1 ∈ range r)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ z, max x z ≤ ∑ i, w i * max (r i) z ∧
        (clamp z ∈ range r → (∑ i, w i * max (r i) z) = max x z) := by
  obtain ⟨i0,hi0⟩ := h0
  obtain ⟨i1,hi1⟩ := h1
  obtain ⟨l,hl,hl'⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => r i ≤ x)) r
    ⟨i0,by simp [hi0,hx.1]⟩
  obtain ⟨b,hb,hb'⟩ := Finset.exists_min_image (Finset.univ.filter (fun i => x ≤ r i)) r
    ⟨i1,by simp [hi1,hx.2]⟩
  have hxl := (Finset.mem_filter.mp hl).2
  have hxb := (Finset.mem_filter.mp hb).2
  rcases hxl.eq_or_lt with rfl | hxl'
  · refine ⟨fun i => if i = l then 1 else 0, by intro i; dsimp; split <;> norm_num, by simp, ?_⟩
    intro z
    simp [ite_mul]
  let t := (x-r l)/(r b-r l)
  have hpos := sub_pos.mpr (hxl'.trans_le hxb)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxl) hpos.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hpos).mpr (sub_le_sub_right hxb _))
  have he : (1-t)*r l + t*r b = x := by
    have hh : t*(r b-r l) = x-r l := div_mul_cancel₀ _ hpos.ne'
    linarith
  refine ⟨fun i => (if i = l then 1-t else 0) + (if i = b then t else 0),
    ?_, by simp [Finset.sum_add_distrib], ?_⟩
  · intro i
    exact add_nonneg (by split <;> first | assumption | simp) (by split <;> first | assumption | simp)
  intro z
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  constructor
  · refine max_le ?_ ?_
    · exact he.ge.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht1)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ht0))
    · exact (show z ≤ (1-t)*z + t*z by apply le_of_eq; ring).trans
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ht1)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0))
  · intro hz
    have hz' : z ≤ r l ∨ r b ≤ z := by
      by_cases h : z ≤ 0
      · exact Or.inl (h.trans (hr.1 l))
      by_cases h' : 1 ≤ z
      · exact Or.inr ((hr.2 b).trans h')
      rw [clamp, max_eq_right (not_le.mp h).le, min_eq_right (not_le.mp h').le] at hz
      obtain ⟨i,rfl⟩ := hz
      rcases le_total (r i) x with hi | hi
      · exact Or.inl (hl' i (by simp [hi]))
      · exact Or.inr (hb' i (by simp [hi]))
    rcases hz' with h | h
    · rw [max_eq_left h, max_eq_left (h.trans (hxl.trans hxb)), max_eq_left (h.trans hxl)]
      exact he
    · rw [max_eq_right h, max_eq_right ((hxl.trans hxb).trans h), max_eq_right (hxb.trans h)]
      ring

theorem round_list (hr : r ∈ Icc 0 1) (h0 : 0 ∈ range r) (h1 : 1 ∈ range r)
    (hK : 1 ≤ K) (hy : ∀ i, y i ∈ Icc 0 1) :
    ∃ w : ι → ℝ, w ∈ Icc 0 1 ∧ (∑ i, w i) = 1 ∧
      ∀ z, (∑ j, max (y j) z)/K ≤ ∑ i, w i * max (r i) z ∧
        (clamp z ∈ range r → (∑ i, w i * max (r i) z) = (∑ j, max (y j) z)/K) := by
  choose b hb hb' h using fun j => round_one hr h0 h1 (hy j)
  let w := fun i => (∑ j, b j i)/K
  have hw (i) : 0 ≤ w i := div_nonneg (Finset.sum_nonneg fun j _ => hb j i) (by positivity)
  have hs : ∑ i, w i = 1 := by
    simp only [w, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp [hb', div_self (show (K:ℝ) ≠ 0 by positivity)]
  refine ⟨w, ⟨hw,fun i => ?_⟩,hs,?_⟩
  · exact (Finset.single_le_sum (f:=w) (fun j _ => hw j) (Finset.mem_univ i)).trans_eq hs
  intro z
  simp only [w, div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]
  exact ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum (fun j _ => (h j z).1)) (by positivity),
    fun hz => congrArg (· / (K:ℝ)) (Finset.sum_congr rfl fun j _ => (h j z).2 hz)⟩

/-- Hold all but one draw fixed. After averaging the other draws, replacing
that draw by its rounded version still cannot decrease the maximum. -/
theorem round_one_draw (hw : 0 ≤ q.2.1)
    (h : ∀ z, (∑ j, max (y j) z)/K ≤ ∑ i, q.2.1 i * max (q.1 i) z)
    (n : ℕ) (b : ℝ) :
    (∑ j, prophet q n (max (y j) b))/K ≤
      ∑ i, q.2.1 i * prophet q n (max (q.1 i) b) := by
  induction n generalizing b with
  | zero => exact h _
  | succ n ih =>
    simp only [prophet, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_div, Finset.sum_comm (f:=fun i j =>
      q.2.1 i * (q.2.1 j * prophet q n (max (q.1 j) (max (q.1 i) b))))]
    apply Finset.sum_le_sum
    intro i _
    have hi := mul_le_mul_of_nonneg_left (ih (max (q.1 i) b)) (hw i)
    simp only [← mul_div_assoc, Finset.mul_sum] at hi
    refine le_trans (le_of_eq ?_) (hi.trans_eq ?_)
    · apply congrArg (· / (K:ℝ))
      exact Finset.sum_congr rfl fun j _ => by rw [max_left_comm]
    · apply Finset.sum_congr rfl
      intro j _
      rw [mul_left_comm, max_left_comm]

theorem round_prophet (hw : 0 ≤ q.2.1)
    (h : ∀ z, (∑ j, max (y j) z)/K ≤ ∑ i, q.2.1 i * max (q.1 i) z)
    (hK : 1 ≤ K) (hy : ∀ i, 0 ≤ y i) (n : ℕ) (b : ℝ) :
    P (empirical y) b n ≤ prophet q n b := by
  have hν := empirical_offer hK hy
  induction n generalizing b with
  | zero => exact (P_zero b hν).le
  | succ n ih =>
    rw [P_succ _ _ hν, empirical_integral, prophet]
    refine le_trans ?_ (round_one_draw hw h n b)
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => ih _) (by positivity)

/-- The extra slot is the upper endpoint. V₀ and U₀ already give 0 and d.
Repeated knots are harmless and any individual slot may have zero probability. -/
abbrev Knots (n : ℕ) := Option (Fin n ⊕ Fin n)

def knots (p : LP K) : Knots n → ℝ
  | none => 1
  | some (.inl j) => clamp (p.V j)
  | some (.inr j) => clamp (p.U j)

theorem clamp_mem (z : ℝ) : clamp z ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem rounded_feasible {p : LP K} (hn : 1 ≤ n) (hK : 1 ≤ K) (hp : p.feasible n) :
    ∃ q : Params (Knots n), feasible n q ∧ p.objective n ≤ objective n q := by
  let r := knots (n:=n) p
  have hr (i : Knots n) : r i ∈ Icc (0:ℝ) 1 := by
    rcases i with _ | (i|i)
    · exact ⟨zero_le_one,le_refl _⟩
    · exact clamp_mem _
    · exact clamp_mem _
  have h0 : 0 ∈ range r :=
    ⟨some (.inl ⟨0,hn⟩), by simp [r,knots,clamp,hp.2.2.2.2.2.1]⟩
  have h1 : 1 ∈ range r := ⟨none,rfl⟩
  have hy := hp.2.2.2.2.1
  have hr' : r ∈ Icc 0 1 := ⟨fun i => (hr i).1,fun i => (hr i).2⟩
  obtain ⟨w,hw,hs,h⟩ := round_list hr' h0 h1 hK (y:=p.y) fun i => (hy i).1
  let q : Params (Knots n) := ⟨r,w,p.d,p.a⟩
  refine ⟨q,⟨hr',hw,hp.2.2.1,hp.2.1,hs,recursion_le hp hw.1 rfl ?_⟩,?_⟩
  · intro j hj
    have he (z) (hz : clamp z ∈ range r) : next q z ≤ p.update z :=
      (congrArg (p.a + ·) ((h z).2 hz)).le
    exact ⟨he _ ⟨some (.inl ⟨j,hj⟩),rfl⟩, he _ ⟨some (.inr ⟨j,hj⟩),rfl⟩⟩
  · rw [empirical_objective p hK hn hp]
    exact add_le_add_right (round_prophet (q:=q) hw.1 (fun z => (h z).1)
      hK (fun i => (hy i).1.1) n p.d) _

/-- Attainment of the exact 2n+1-slot optimum. It suffices to round the
uniform lists: their approximation error tends to zero, while the number
of slots after rounding depends only on n. -/
theorem attained (n : ℕ) (hn : 1 ≤ n) :
    ∃ q : Params (Knots n), feasible n q ∧ objective n q = (cn n)⁻¹ := by
  have hne : {q : Params (Knots n) | feasible n q}.Nonempty := by
    obtain ⟨p,hp,_⟩ := one_feasible n 1 le_rfl
    obtain ⟨q,hq,_⟩ := rounded_feasible hn le_rfl hp
    exact ⟨q,hq⟩
  obtain ⟨q,hq,hm⟩ := (compact (Knots n) n).exists_isMaxOn hne
    (continuous_objective n).continuousOn
  refine ⟨q,hq,le_antisymm (objective_upper hq) ?_⟩
  have hΩ (K : ℕ) (hK : 1 ≤ K) : Ω n K ≤ objective n q := by
    refine csSup_le ⟨1,one_feasible n K hK⟩ ?_
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨q',hq',h⟩ := rounded_feasible hn hK hp
    exact h.trans (hm hq')
  by_contra! h
  have he := sub_pos.mpr h
  obtain ⟨k,hk⟩ := exists_nat_gt ((n:ℝ)/((cn n)⁻¹ - objective n q))
  have hk0 : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk' : 1 ≤ k := by exact_mod_cast hk0
  have hh : (n:ℝ)/k < (cn n)⁻¹ - objective n q := by
    rw [div_lt_iff₀ hk0, mul_comm]
    exact (div_lt_iff₀ he).mp hk
  linarith [inv_le_omega_add n k hn hk', hΩ k hk']

end Discrete

end Sharp.IID.Finite
