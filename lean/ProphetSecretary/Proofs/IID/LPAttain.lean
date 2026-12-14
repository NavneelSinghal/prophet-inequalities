module

public import ProphetSecretary.Proofs.IID.LPDiscrete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! iid/finite-horizons.tex, “Rational linear programs and algebraicity”.
Attainment in the family of uniform-list programs and elimination of auxiliary maxima. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID.Finite

variable {μ : Law} {d a : ℝ} {K n : ℕ} {y : Fin K → ℝ}

namespace Discrete
variable {q : Params (Fin K)}

def uniformSet (n K : ℕ) : Set (Params (Fin K)) :=
  {q | feasible n q ∧ Monotone q.1 ∧ ∀ i, q.2.1 i = 1 / K}

theorem uniform_compact (n K : ℕ) : IsCompact (uniformSet n K) := by
  have hm : IsClosed {q : Params (Fin K) | Monotone q.1} :=
    isClosed_monotone.preimage continuous_fst
  have hw : IsClosed {q : Params (Fin K) | ∀ i, q.2.1 i = 1 / K} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  exact (compact (Fin K) n).inter_right (hm.inter hw)

theorem uniform_update (hw : ∀ i, q.2.1 i = 1 / K) (z : ℝ) :
    next q z = q.2.2.2 + (∑ i, max (q.1 i) z) / K := by
  simp only [next, hw, ← Finset.mul_sum, mul_one, div_eq_inv_mul]

theorem uniform_prophet (h : q ∈ uniformSet n K) :
    objective n q = n*q.2.2.2 + P (empirical q.1) q.2.2.1 n := by
  have he : law q = empirical q.1 := by
    simp only [law, h.2.2, empirical, Finset.smul_sum]
  rw [objective, ← prophet_eq h.1, he]

theorem uniform_of_lp {p : LP K} (hn : 1 ≤ n) (hK : 1 ≤ K) (hp : p.feasible n) :
    ∃ q ∈ uniformSet n K, objective n q = p.objective n := by
  let q : Params (Fin K) := ⟨p.y, fun _ => 1/K, p.d, p.a⟩
  have hw : ∀ i, q.2.1 i = 1/K := fun _ => rfl
  have hy := hp.2.2.2.2.1
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hw' : q.2.1 ∈ Icc 0 1 :=
    ⟨fun _ => by change 0 ≤ 1/(K:ℝ); positivity, fun _ =>
      (div_le_one (by positivity : 0 < (K:ℝ))).mpr hk⟩
  have h : q ∈ uniformSet n K := by
    refine ⟨⟨⟨fun i => (hy i).1.1, fun i => (hy i).1.2⟩, hw',hp.2.2.1,hp.2.1,?_,
      recursion_le (q:=q) hp hw'.1 rfl ?_⟩, hp.2.2.2.1,hw⟩
    · simp [hw,mul_inv_cancel₀ (show (K:ℝ) ≠ 0 by positivity)]
    · intro j _
      exact ⟨(uniform_update hw _).le, (uniform_update hw _).le⟩
  exact ⟨q,h,by rw [uniform_prophet h, empirical_objective p hK hn hp]⟩

theorem lp_of_uniform (hn : 1 ≤ n) (hK : 1 ≤ K) (h : q ∈ uniformSet n K) :
    ∃ p : LP K, p.feasible n ∧ p.objective n = objective n q := by
  obtain ⟨k,hk,hcut⟩ := list_cut h.2.1 q.2.2.1
  let p : LP K := ⟨q.1,k,q.2.2.1,q.2.2.2,v q,u q⟩
  have he (z) : p.update z = next q z := (uniform_update h.2.2 z).symm
  have hp : p.feasible n := by
    refine ⟨hk,h.1.2.2.2.1,h.1.2.2.1,h.2.1,fun i =>
      ⟨⟨h.1.1.1 i,h.1.1.2 i⟩,fun hi => le_of_not_gt (fun h => hi.not_ge ((hcut i).mp h)),
       fun hi => ((hcut i).mpr hi).le⟩,rfl,rfl,h.1.2.2.2.2.2,?_⟩
    intro j _
    rw [he,he]
    change next q (v q j) ≤ v q (j+1) ∧ ((j:ℝ)+1) * next q (u q j) +
      max q.2.2.1 (v q (j+1)) ≤ ((j:ℝ)+2) * u q (j+1)
    rw [u,mul_div_cancel₀ _ (by positivity)]
    exact ⟨le_rfl,le_rfl⟩
  exact ⟨p,hp,by rw [uniform_prophet h, empirical_objective p hK hn hp]⟩

/-- Attainment for the family of linear programs, by restricting to
the continuous equality recursion on a compact domain. -/
theorem lp_attained (n K : ℕ) (hn : 1 ≤ n) (hK : 1 ≤ K) :
    ∃ p : LP K, p.feasible n ∧ p.objective n = Ω n K := by
  have hne : (uniformSet n K).Nonempty := by
    obtain ⟨p,hp,_⟩ := one_feasible n K hK
    obtain ⟨q,hq,_⟩ := uniform_of_lp hn hK hp
    exact ⟨q,hq⟩
  obtain ⟨q,hq,hm⟩ := (uniform_compact n K).exists_isMaxOn hne
    (continuous_objective n).continuousOn
  obtain ⟨p,hp,he⟩ := lp_of_uniform hn hK hq
  refine ⟨p,hp,le_antisymm (objective_le_omega p hn hK hp) ?_⟩
  rw [he]
  refine csSup_le ⟨1,one_feasible n K hK⟩ ?_
  rintro _ ⟨p',hp',rfl⟩
  obtain ⟨q',hq',he'⟩ := uniform_of_lp hn hK hp'
  exact he'.ge.trans (hm hq')

end Discrete

end Sharp.IID.Finite

namespace Sharp.IID.Finite

/-- Auxiliary variables in the linear programs of iid/finite-horizons.tex,
lines 24–38. For each of the n rows, A bounds the ordinary maxima in
state V, B those in state U, and D the maximum at the constant offer.
The index k is held fixed in each program. -/
def linearConstraints {K n : ℕ} (p : LP K) (A B : Fin n → Fin K → ℝ) (D : Fin n → ℝ) :=
  p.k ≤ K ∧ p.a ∈ Icc 0 1 ∧ p.d ∈ Icc 0 1 ∧ Monotone p.y ∧
  (∀ i, p.y i ∈ Icc 0 1 ∧ (i.val < p.k → p.y i ≤ p.d) ∧ (p.k ≤ i.val → p.d ≤ p.y i)) ∧
  p.V 0 = 0 ∧ p.U 0 = p.d ∧ p.U n ≤ 1 ∧
  ∀ j : Fin n,
    (∀ i, p.y i ≤ A j i ∧ p.V j ≤ A j i ∧ p.y i ≤ B j i ∧ p.U j ≤ B j i) ∧
    p.d ≤ D j ∧ p.V (j.val+1) ≤ D j ∧
    p.a + (∑ i, A j i)/K ≤ p.V (j.val+1) ∧
    ((j.val:ℝ)+1)*(p.a + (∑ i, B j i)/K) + D j ≤ ((j.val:ℝ)+2)*p.U (j.val+1)

theorem feasible_iff_linear {K : ℕ} (p : LP K) (n : ℕ) :
    p.feasible n ↔ ∃ (A B : Fin n → Fin K → ℝ) (D : Fin n → ℝ), linearConstraints p A B D := by
  constructor
  · rintro ⟨hk,ha,hd,hm,hy,hv,hu,hun,h⟩
    refine ⟨fun j i => max (p.y i) (p.V j), fun j i => max (p.y i) (p.U j),
      fun j => max p.d (p.V (j.val+1)), hk,ha,hd,hm,hy,hv,hu,hun,fun j =>
      ⟨fun _ => ⟨le_max_left _ _,le_max_right _ _,le_max_left _ _,le_max_right _ _⟩,
       le_max_left _ _,le_max_right _ _,h j j.isLt⟩⟩
  · rintro ⟨A,B,D,hk,ha,hd,hm,hy,hv,hu,hun,h⟩
    refine ⟨hk,ha,hd,hm,hy,hv,hu,hun,?_⟩
    intro k hkn
    let j : Fin n := ⟨k,hkn⟩
    obtain ⟨hw,hd',hv',hA,hB⟩ := h j
    have hh (z : ℝ) (w : Fin K → ℝ) (h : ∀ i, p.y i ≤ w i ∧ z ≤ w i) :
        p.update z ≤ p.a + (∑ i, w i)/K :=
      add_le_add_right (div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => max_le (h i).1 (h i).2) (by positivity)) _
    exact ⟨(hh _ (A j) fun i => ⟨(hw i).1,(hw i).2.1⟩).trans hA,
      (add_le_add (mul_le_mul_of_nonneg_left (hh _ (B j) fun i => (hw i).2.2)
        (by positivity)) (max_le hd' hv')).trans hB⟩

end Sharp.IID.Finite
