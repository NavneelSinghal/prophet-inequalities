module

public import ProphetSecretary.Proofs.IID.LPAttain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! iid/finite-horizons.tex, “Rational linear programs and algebraicity”.
Rationality of the optimum of each family of linear programs, and the error for RN. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID.Finite

variable {μ : Law} {d a : ℝ} {K n : ℕ} {y : Fin K → ℝ}

namespace LinearProgram
variable {D : ℝ →ₗ[ℚ] ℝ} {a b : ℝ}

/-- If an objective is irrational, a rational-linear functional can
vanish on every rational and take value one at that objective. -/
theorem direction (h : ¬rational a) : ∃ D : ℝ →ₗ[ℚ] ℝ, D 1 = 0 ∧ D a = 1 := by
  let S := Submodule.span ℚ {(1:ℝ)}
  have h0 : S.mkQ 1 = 0 := (Submodule.Quotient.mk_eq_zero S).mpr
    (Submodule.subset_span (mem_singleton _))
  have h1 : S.mkQ a ≠ 0 := by
    intro he
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero S).mp he)
    exact h ⟨q,by simpa [Rat.smul_def] using hq⟩
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ h1
  refine ⟨(Algebra.linearMap ℚ ℝ).comp (f.comp S.mkQ), ?_, ?_⟩
  · simp [h0]
  · simp only [LinearMap.comp_apply, hf]; simp

def move (D : ℝ →ₗ[ℚ] ℝ) (t : ℝ) : ℝ →ₗ[ℚ] ℝ := LinearMap.id + t • D

theorem move_apply (D : ℝ →ₗ[ℚ] ℝ) (t a : ℝ) : move D t a = a + t * D a := rfl

theorem move_le (D : ℝ →ₗ[ℚ] ℝ) (h : a ≤ b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), move D t a ≤ move D t b := by
  rcases h.eq_or_lt with rfl | h
  · exact .of_forall fun _ => le_rfl
  have ha : Continuous (fun t => move D t a) := by simp only [move_apply]; fun_prop
  have hb : Continuous (fun t => move D t b) := by simp only [move_apply]; fun_prop
  exact ((ha.continuousWithinAt.tendsto.eventually_lt hb.continuousWithinAt.tendsto)
    (by simpa [move_apply] using h)).mono fun _ ht => ht.le

theorem move_max (D : ℝ →ₗ[ℚ] ℝ) (a b : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), max (move D t a) (move D t b) = move D t (max a b) := by
  rcases le_total a b with h | h
  · filter_upwards [move_le D h] with _ ht
    rw [max_eq_right h, max_eq_right ht]
  · filter_upwards [move_le D h] with _ ht
    rw [max_eq_left h, max_eq_left ht]

theorem move_unit (hD : D 1 = 0) (t : ℝ) : move D t 1 = 1 := by
  simp [move_apply, hD]

theorem move_interval (hD : D 1 = 0) (h : a ∈ Icc (0:ℝ) 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), move D t a ∈ Icc (0:ℝ) 1 := by
  filter_upwards [move_le D h.1, move_le D h.2] with t hl hu
  rw [map_zero] at hl
  rw [move_unit hD] at hu
  exact ⟨hl,hu⟩

theorem mul_rat (T : ℝ →ₗ[ℚ] ℝ) (a : ℝ) (r : ℚ) :
    T ((r:ℝ)*a) = (r:ℝ) * T a := by
  simpa only [Rat.smul_def] using T.map_smul r a

theorem mul_nat (T : ℝ →ₗ[ℚ] ℝ) (a : ℝ) (i : ℕ) :
    T ((i:ℝ)*a) = (i:ℝ) * T a := by
  simpa using mul_rat T a i

theorem div_nat (T : ℝ →ₗ[ℚ] ℝ) (a : ℝ) (i : ℕ) :
    T (a/i) = T a / i := by
  simpa only [Rat.cast_inv, Rat.cast_natCast, div_eq_inv_mul] using mul_rat T a (i:ℚ)⁻¹

def push (T : ℝ →ₗ[ℚ] ℝ) (p : LP K) : LP K :=
  ⟨T ∘ p.y,p.k,T p.d,T p.a,T ∘ p.V,T ∘ p.U⟩

theorem push_objective (T : ℝ →ₗ[ℚ] ℝ) (p : LP K) (n : ℕ) :
    (push T p).objective n = T (p.objective n) := by
  have h1 : T (((p.k:ℝ)/K)^n * p.d) = ((p.k:ℝ)/K)^n * T p.d := by
    simpa using mul_rat T p.d (((p.k:ℚ)/K)^n)
  simp only [push,Function.comp_apply,LP.objective,map_add,mul_nat,h1,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [apply_ite T]
  refine if_congr Iff.rfl ?_ (map_zero T).symm
  exact (show T _ = _ by
      simpa only [Rat.cast_sub, Rat.cast_pow, Rat.cast_div, Rat.cast_add, Rat.cast_one,
        Rat.cast_natCast] using mul_rat T (p.y i)
          ((((i.val:ℚ)+1)/K)^n - ((i.val:ℚ)/K)^n)).symm

theorem push_update (D : ℝ →ₗ[ℚ] ℝ) (p : LP K) (z : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (push (move D t) p).update (move D t z) =
      move D t (p.update z) := by
  filter_upwards [eventually_all.mpr fun i => move_max D (p.y i) z] with t ht
  simp only [LP.update,push,Function.comp_apply,map_add,div_nat,map_sum,ht]

theorem row (D : ℝ →ₗ[ℚ] ℝ) {p : LP K} (hp : p.feasible n) {j : ℕ} (hj : j < n) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      let q := push (move D t) p
      q.update (q.V j) ≤ q.V (j+1) ∧
        ((j:ℝ)+1)*q.update (q.U j) + max q.d (q.V (j+1)) ≤ ((j:ℝ)+2)*q.U (j+1) := by
  obtain ⟨_,_,_,_,_,_,_,_,hr⟩ := hp
  filter_upwards [move_le D (hr j hj).1, move_le D (hr j hj).2, push_update D p (p.V j),
    push_update D p (p.U j), move_max D p.d (p.V (j+1))] with t hv hu hev heu hem
  dsimp only
  constructor
  · exact hev.le.trans hv
  · have h1 (z : ℝ) : move D t (((j:ℝ)+1)*z) = ((j:ℝ)+1)*move D t z := by
      simpa using mul_rat (move D t) z ((j:ℚ)+1)
    have h2 (z : ℝ) : move D t (((j:ℝ)+2)*z) = ((j:ℝ)+2)*move D t z := by
      simpa using mul_rat (move D t) z ((j:ℚ)+2)
    rw [map_add, h1, h2, ← heu, ← hem] at hu
    exact hu

theorem push_feasible (hD : D 1 = 0) {p : LP K} (hp : p.feasible n) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (push (move D t) p).feasible n := by
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), Monotone ((move D t) ∘ p.y) := by
    have hh : ∀ i j, ∀ᶠ t in 𝓝[>] (0:ℝ), i ≤ j → move D t (p.y i) ≤ move D t (p.y j) := by
      intro i j
      by_cases h : i ≤ j
      · exact (move_le D (hp.2.2.2.1 h)).mono fun _ ht _ => ht
      · exact .of_forall fun _ h' => (h h').elim
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hh i)] with t ht
    exact fun i j h => ht i j h
  have hy : ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), move D t (p.y i) ∈ Icc (0:ℝ) 1 ∧
      (i.val < p.k → move D t (p.y i) ≤ move D t p.d) ∧
      (p.k ≤ i.val → move D t p.d ≤ move D t (p.y i)) := by
    intro i
    obtain ⟨hy,h1,h2⟩ := hp.2.2.2.2.1 i
    apply (move_interval hD hy).and
    rcases lt_or_ge i.val p.k with h | h
    · exact (move_le D (h1 h)).mono fun _ ht => ⟨fun _ => ht,fun h' => (h.not_ge h').elim⟩
    · exact (move_le D (h2 h)).mono fun _ ht => ⟨fun h' => (h'.not_ge h).elim,fun _ => ht⟩
  have hr := (eventually_all_finset (Finset.range n)).mpr
    (fun _ hj => row D hp (Finset.mem_range.mp hj))
  obtain ⟨hk,ha,hd,_,_,hv,hu,hun,_⟩ := hp
  filter_upwards [hm,eventually_all.mpr hy,hr,move_interval hD ha,move_interval hD hd,
    move_le D hun] with t hmt hyt hrt hat hdt hut
  rw [move_unit hD] at hut
  exact ⟨hk,hat,hdt,hmt,hyt,by simp [push,hv],by simp [push,hu],hut,
    fun j hj => hrt j (Finset.mem_range.mpr hj)⟩

end LinearProgram

open LinearProgram

/-- Only finitely many inequalities are used, so one sufficiently small
perturbation respects all of them. Equalities are preserved exactly by
rational linearity, including ties at a maximum. -/
theorem omega_rational (n K : ℕ) (hn : 1 ≤ n) (hK : 1 ≤ K) : rational (Ω n K) := by
  obtain ⟨p,hp,he⟩ := Discrete.lp_attained n K hn hK
  by_contra h
  obtain ⟨D,hD,h1⟩ := direction h
  obtain ⟨t,ht,ht'⟩ := ((push_feasible hD hp).and self_mem_nhdsWithin).exists
  have hh := objective_le_omega _ hn hK ht
  change 0 < t at ht'
  rw [push_objective, he, move_apply, h1, mul_one] at hh
  exact (lt_add_of_pos_right _ ht').not_ge hh

theorem rn_rational (n : ℕ) (hn : 1 ≤ n) : rational (RN n) := by
  obtain ⟨q,hq⟩ := omega_rational n (n^2) hn (by exact one_le_pow₀ hn)
  exact ⟨q⁻¹,by rw [Rat.cast_inv,hq,RN]⟩

theorem rn_approx (n : ℕ) (hn : 1 ≤ n) : RN n - cn n ∈ Icc 0 (1/(n:ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk := one_le_pow₀ (n:=2) hn
  have hΩ := one_le_omega n (n^2) hn hk
  have hΩ' : 0 < Ω n (n^2) := zero_lt_one.trans_le hΩ
  have hc := cn_pos n
  obtain ⟨hl,hu⟩ := lp_bounds n (n^2) hn hk
  have hle : cn n ≤ RN n := by
    simpa [RN] using (inv_le_inv₀ (inv_pos.mpr hc) hΩ').mpr hl
  have hc1 : cn n ≤ 1 := hle.trans (inv_le_one_of_one_le₀ hΩ)
  rw [Nat.cast_pow, show (n:ℝ)/(n:ℝ)^2 = 1/(n:ℝ) by field_simp, ← one_div (cn n),
    div_le_iff₀ hc, add_mul] at hu
  refine ⟨sub_nonneg.mpr hle, ?_⟩
  have hm : 1/(n:ℝ) * cn n ≤ 1/(n:ℝ) :=
    mul_le_of_le_one_right (by positivity) hc1
  have ht := le_mul_of_one_le_left (sub_nonneg.mpr hle) hΩ
  have hi : Ω n (n^2) * RN n = 1 := mul_inv_cancel₀ hΩ'.ne'
  linarith

theorem rn_horizon (n : ℕ) (hn : 2 ≤ n)
    (h : cn n - C ∈ Icc 0 (1.41 / ((n:ℝ)+1))) :
    rational (RN n) ∧ RN n - C ∈ Icc 0 (1.41 / ((n:ℝ)+1) + 1/(n:ℝ)) := by
  have hn' : 1 ≤ n := by omega
  have hh := rn_approx n hn'
  exact ⟨rn_rational n hn',by constructor <;> linarith [hh.1,hh.2,h.1,h.2]⟩

end Sharp.IID.Finite
