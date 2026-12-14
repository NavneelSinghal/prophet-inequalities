module

public import ProphetSecretary.Proofs.Games.PoolOneGain
public import ProphetSecretary.Proofs.Games.PoolOneComparison
public import ProphetSecretary.Proofs.Games.FlowDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pool a single label by comparing its continuation equation with the
one for the game where the label has become an independent stream. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Pool
open Game Flow

variable {G : Game} {i : ℕ} {S : Finset ℕ} {B t : ℝ}

private def error (G : Game) (i : ℕ) (S : Finset ℕ) (t : ℝ) :=
  continuation (poolOne G i) S t -
    ((1-t)*continuation G S t + t*continuation G (insert i S) t)

private def rate (G : Game) (i : ℕ) (S : Finset ℕ) (t : ℝ) :=
  income (poolOne G i) S t -
    ((1-t)*income G S t + t*income G (insert i S) t +
      (continuation G (insert i S) t - continuation G S t))

private def term (G : Game) (S : Finset ℕ) (t : ℝ) (j : ℕ) :=
  (gain (G.law j) (continuation G (S.erase j) t)
    + continuation G (S.erase j) t - continuation G S t) / t

private theorem label_rate (h : regular G B)
    (hS : (S : Set ℕ) ⊆ (poolOne G i).active)
    (ht : t ∈ Ioo (0:ℝ) 1) (j : ℕ) (hj : j ∈ S) (he : error G i (S.erase j) t ≤ 0) :
    term (poolOne G i) S t j ≤
      (1-t)*term G S t j + t*term G (insert i S) t j - error G i S t / t := by
  have hn : i ≠ j := fun hij => (hS hj).2 (congrArg Nat.succ hij.symm)
  have ho := (h.1.2.2.1 j (hS hj).1).1
  have hl := label_convex ho (Ioo_subset_Icc_self ht) (sub_nonpos.mp he)
  unfold term
  rw [Finset.erase_insert_of_ne hn,show (poolOne G i).law j = G.law j from rfl,
    ← mul_div_assoc,← mul_div_assoc,← add_div,← sub_div]
  refine div_le_div_of_nonneg_right ?_ ht.1.le
  unfold error
  linarith only [hl]

private theorem rate_le (h : regular G B) (hi : i ∈ G.active)
    (hS : (S : Set ℕ) ⊆ (poolOne G i).active)
    (ht : t ∈ Ioo (0:ℝ) 1) (he : 0 ≤ error G i S t)
    (ih : ∀ j ∈ S, error G i (S.erase j) t ≤ 0) :
    rate G i S t ≤ -((S.card:ℝ)*(error G i S t / t)) := by
  have hn : i ∉ S := fun hi => (hS hi).2 rfl
  have hm : continuation G S t ≤ continuation G (insert i S) t :=
    v_mono h.1 (Ioo_subset_Icc_self ht)
      (Finset.coe_subset.mpr (Finset.subset_insert _ _))
  have hs := stream_le h hi (Ioo_subset_Icc_self ht) (sub_nonneg.mp he) hm
  have hl := Finset.sum_le_sum (s:=S) (fun j hj => label_rate h hS ht j hj (ih j hj))
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at hl
  have hc : t * term G (insert i S) t i =
      gain (G.law i) (continuation G S t) + continuation G S t -
        continuation G (insert i S) t := by
    rw [term,Finset.erase_insert hn,mul_div_cancel₀ _ ht.1.ne']
  have hu (R : Game) (T : Finset ℕ) :
      income R T t = R.J + gain R.ν (continuation R T t) + ∑ j ∈ T, term R T t j := rfl
  rw [rate,hu,hu,hu,Finset.sum_insert hn,show (poolOne G i).J = G.J from rfl]
  linarith only [hc,hl,hs]

private theorem at_zero (hb : G.bonus = 0) : continuation G ∅ 0 = 0 := by
  let R := G.subset ∅ 0
  have hr : R.bounded 0 := by simp [R,Game.subset,bounded,intensity]
  have hl := wait_le_V hr
  have hu := Game.V_upper hr
  rw [continuation,Finset.coe_empty]
  change R.V = 0
  have hj : R.J = 0 := zero_mul _
  have hb' : R.bonus = 0 := hb
  rw [hb',hj,add_zero] at hl
  rw [hb',hj,abs_zero,add_zero,add_zero] at hu
  exact le_antisymm hu hl

theorem one (h : regular G B) (hf : regular (poolOne G i) B) (hi : i ∈ G.active)
    (S : Finset ℕ) (hS : (S : Set ℕ) ⊆ (poolOne G i).active) (s : ℝ)
    (hs : s ∈ Ioc (0:ℝ) 1) :
    continuation (poolOne G i) S s ≤
      (1-s)*continuation G S s + s*continuation G (insert i S) s := by
  induction S using Finset.strongInductionOn generalizing s with
  | _ S ih =>
    have hT : (S : Set ℕ) ⊆ G.active := fun _ hj => (hS hj).1
    have hu : ((insert i S : Finset ℕ) : Set ℕ) ⊆ G.active := by
      simpa only [Finset.coe_insert] using insert_subset hi hT
    have hc : ContinuousOn (error G i S) (Icc 0 1) :=
      (Cut.continuous_v hf.1 hf.2.1 S).sub
        (((continuousOn_const.sub continuousOn_id).mul (Cut.continuous_v h.1 h.2.1 S)).add
        (continuousOn_id.mul (Cut.continuous_v h.1 h.2.1 (insert i S : Finset ℕ))))
    apply sub_nonpos.mp
    refine Pool.compare (n:=S.card) (d:=rate G i S) hc ?_ ?_ ?_ hs
    · intro hn
      simp [error,Finset.card_eq_zero.mp hn,at_zero hf.2.1,at_zero h.2.1]
    · intro t ht
      have ha := hasDerivAt_income hf hS (first_equation _ _ hf _ hS) ht
      have hb := hasDerivAt_income h hT (first_equation _ _ h _ hT) ht
      have hd := hasDerivAt_income h hu (first_equation _ _ h _ hu) ht
      refine (ha.fun_sub ((((hasDerivAt_id' t).const_sub 1).fun_mul hb).fun_add
        ((hasDerivAt_id' t).fun_mul hd))).congr_deriv ?_
      unfold rate
      ring
    · intro t ht he
      refine rate_le h hi hS ht he fun j hj => sub_nonpos.mpr ?_
      exact ih _ (Finset.erase_ssubset hj)
        (fun _ hl => hS (Finset.mem_of_mem_erase hl)) t (Ioo_subset_Ioc_self ht)

end Sharp.PS.Pool
