module

public import ProphetSecretary.Proofs.Prices.ConditionalAverage
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Generating polynomial and thinning identity of ran.tex:869–895.
Use relative time u=s/ξ. The stream mass l and running contribution r
already include the initial horizon. The coefficients k and c are
the odds and the odds times the conditional mean excess. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Prices.Conditional
open PS.Flow

structure Plan where
  a : ℝ
  l : ℝ
  r : ℝ
  k : ℕ → ℝ
  c : ℕ → ℝ

namespace Plan
variable (P : Plan)

def gen (S : State) (u z : ℝ) :=
  exp (P.l*u*z) * ∏ j ∈ S, (1+P.k j*z)

def b (S : State) (u z : ℝ) :=
  u*P.r*P.gen S u z + ∑ j ∈ S, P.c j * P.gen (S.erase j) u z

def B (S : State) (u : ℝ) := ∫ z in (0:ℝ)..1, P.b S u z
def surplus (S : State) (u : ℝ) := pos (P.a - P.B S u)
def eligible (S : State) (u : ℝ) := ind (P.B S u < P.a)
def accept (S : State) (u : ℝ) := P.eligible S u * P.gen S u 1

structure Good (S : State) : Prop where
  a : 0 < P.a
  l : 0 ≤ P.l
  r : 0 ≤ P.r
  k : ∀ i ∈ S, 0 ≤ P.k i
  c : ∀ i ∈ S, 0 ≤ P.c i

variable {S A : State} {i : ℕ} {u z : ℝ}

theorem Good.sub {P : Plan} (h : P.Good S) (hA : A ⊆ S) : P.Good A :=
  ⟨h.a,h.l,h.r,fun i hi => h.k i (hA hi), fun i hi => h.c i (hA hi)⟩

theorem gen_cont (S : State) : Continuous (Function.uncurry (P.gen S)) := by
  unfold gen Function.uncurry
  fun_prop

theorem b_cont (S : State) : Continuous (Function.uncurry (P.b S)) := by
  unfold b gen Function.uncurry
  fun_prop

theorem b_z (S : State) (u : ℝ) : Continuous (P.b S u) :=
  (P.b_cont S).comp (continuous_const.prodMk continuous_id)

theorem b_u (S : State) (z : ℝ) : Continuous (fun u => P.b S u z) :=
  (P.b_cont S).comp (continuous_id.prodMk continuous_const)

theorem gen_insert (hi : i ∉ S) (u z : ℝ) :
    P.gen (insert i S) u z = (1+P.k i*z)*P.gen S u z := by
  rw [gen,gen,Finset.prod_insert hi]
  ring

theorem b_insert (hi : i ∉ S) (u z : ℝ) :
    P.b (insert i S) u z = (1+P.k i*z)*P.b S u z + P.c i*P.gen S u z := by
  have hh : (∑ j ∈ S, P.c j * P.gen ((insert i S).erase j) u z) =
      (1+P.k i*z)*(∑ j ∈ S, P.c j * P.gen (S.erase j) u z) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hij : i ≠ j := by rintro rfl; exact hi hj
    rw [Finset.erase_insert_of_ne hij, gen_insert P (fun h => hi (Finset.mem_of_mem_erase h))]
    ring
  rw [b,b,Finset.sum_insert hi,Finset.erase_insert hi,hh,gen_insert P hi]
  ring

theorem gen_thin (S : State) (u z w : ℝ) :
    avg S w (fun A => P.gen A (w*u) z) = P.gen S u (w*z) := by
  induction S using Finset.induction_on with
  | empty => simp [gen, show P.l*(w*u)*z = P.l*u*(w*z) by ring]
  | @insert i S hi ih =>
    have hh : avg S w (fun A => P.gen (insert i A) (w*u) z) =
        (1+P.k i*z)*avg S w (fun A => P.gen A (w*u) z) := by
      rw [← avg_mul]
      apply Finset.sum_congr rfl
      intro A hA
      exact congrArg (weight S A w * ·)
        (P.gen_insert (Finset.notMem_mono (Finset.mem_powerset.mp hA) hi) _ _)
    rw [avg_insert hi,hh,ih,P.gen_insert hi]
    ring

theorem b_thin (S : State) (u z w : ℝ) :
    avg S w (fun A => P.b A (w*u) z) = w*P.b S u (w*z) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [b,gen]
    rw [show P.l*(w*u)*z = P.l*u*(w*z) by ring]
    ring
  | @insert i S hi ih =>
    have hh : avg S w (fun A => P.b (insert i A) (w*u) z) =
        (1+P.k i*z)*avg S w (fun A => P.b A (w*u) z) +
          P.c i*avg S w (fun A => P.gen A (w*u) z) := by
      rw [← avg_mul,← avg_mul,← avg_add]
      apply Finset.sum_congr rfl
      intro A hA
      exact congrArg (weight S A w * ·)
        (P.b_insert (Finset.notMem_mono (Finset.mem_powerset.mp hA) hi) _ _)
    rw [avg_insert hi,hh,ih,P.gen_thin,P.b_insert hi]
    ring

theorem B_thin (S : State) (u : ℝ) {w : ℝ} (hw : 0 < w) :
    avg S w (fun A => P.B A (w*u)) = ∫ z in (0:ℝ)..w, P.b S u z := by
  calc
    _ = ∫ z in (0:ℝ)..1, avg S w (fun A => P.b A (w*u) z) := by
      unfold avg B
      rw [intervalIntegral.integral_finsetSum (f := fun A z => weight S A w * P.b A (w*u) z)
        (fun A _ => ((P.b_z A _).intervalIntegrable _ _).const_mul _)]
      simp only [intervalIntegral.integral_const_mul]
    _ = _ := by
      simp_rw [P.b_thin]
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ hw.ne',
        mul_zero,mul_one,smul_eq_mul,mul_inv_cancel_left₀ hw.ne']

end Plan
end Sharp.Prices.Conditional
