module

public import ProphetSecretary.Proofs.Windows.StripInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Integer comparisons for the weight mesh and the 22 charge intervals. -/
@[expose] public section
open Real Set
namespace Sharp.Windows.Strip.Input
open StripChord WeightsMesh

def item (p : Input) (i : ℕ) := decide (
  p.d.L (i+1) ≤ p.d.L i ∧ p.d.U (i+1) ≤ p.d.U i ∧
  0 ≤ p.d.L (i+1) ∧ 0 ≤ p.d.U (i+1) ∧
  0 ≤ p.ratio i ∧ p.ratio i ≤ S ∧ 0 ≤ p.weight i ∧
  p.weight i*S*S ≤ (S-p.ratio i)*p.d.L (i+1)*p.d.U (i+1) ∧ 0 ≤ p.omega i)

def chargeOK (p : Input) := (List.range 22).all fun j =>
  let b := j*4000/22
  (List.range' b (((j+1)*4000-1)/22+1-b)).all fun i =>
    decide (0 ≤ p.weight i + 22 * (p.charge (j+1)-p.charge j))

def boundOK (p : Input) (r : Row) (j : ℕ) :=
  (List.range (j+1)).all fun k =>
    decide (((k:ℤ)+1)*S ≤ j*(S-gInt r.base) ∨ 4000*p.omega j ≤ k*p.weight k)

def nodesOK (p : Input) (r : Row) := (List.range 4001).all fun i =>
  decide (gInt r.base ≤ p.d.L i ∧ p.d.L i ≤ p.d.U i)

variable {p : Input} {r : Row}

theorem params (hr : p.rangeOK r = true) (hc : p.nodesOK r = true) :
    Parameters (p.test r) r := by
  apply p.parameters r hr
  simpa only [nodesOK,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq] using hc

private theorem scale_le {u v : ℤ} (h : u ≤ v) : (u:ℝ)/S ≤ v/S :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) S_pos.le

private theorem scale_nn {u : ℤ} (h : 0 ≤ u) : (0:ℝ) ≤ u/S :=
  div_nonneg (by exact_mod_cast h) S_pos.le

theorem charges (hc : p.chargeOK = true) (j : ℕ) (hj : j < 22) (i : ℕ)
    (hi : j*4000/22 ≤ i) (hi' : i ≤ ((j+1)*4000-1)/22) :
    0 ≤ scaled p.weight i + 22 * (scaled p.charge (j+1)-scaled p.charge j) := by
  simp only [chargeOK,List.all_eq_true,List.mem_range,List.mem_range',decide_eq_true_eq] at hc
  have he := scale_nn (hc j hj i ⟨i-j*4000/22,by omega,by omega⟩)
  push_cast at he
  unfold scaled
  rw [add_div,mul_div_assoc,sub_div] at he
  exact he

theorem bound {j k : ℕ} (hc : p.boundOK r j = true)
    (hl : ⌊(j:ℝ)*(1-reward r.base)⌋₊ ≤ k) (hk : k ≤ j) :
    scaled p.omega j ≤ (p.test r).t k * scaled p.weight k := by
  simp only [boundOK,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
  rcases hc k (Nat.lt_succ_of_le hk) with h|h
  · have hb := (Nat.lt_floor_add_one ((j:ℝ)*(1-reward r.base))).trans_le
      (add_le_add_left ((Nat.cast_le (α:=ℝ)).mpr hl) 1)
    rw [reward_eq] at hb
    have hh : ((k:ℝ)+1)*S ≤ j*((S:ℝ)-gInt r.base) := by exact_mod_cast h
    have hp := S_pos
    field_simp at hb
    linarith
  · have hh : 4000*(p.omega j:ℝ) ≤ k*(p.weight k:ℝ) := by exact_mod_cast h
    have hp := S_pos
    norm_num only [scaled,Test.t,test,Nat.cast_ofNat]
    field_simp
    linarith

theorem checks (hn : ∀ i < 4000, p.item i = true) (hc : p.chargeOK = true)
    (hb : ∀ j < 4000, p.boundOK r j = true) :
    Checks (p.test r) (scaled p.weight) (scaled p.ratio) (scaled p.omega) := by
  simp only [item,decide_eq_true_eq] at hn
  refine ⟨p.size r,?_,?_,?_,?_,?_,?_,?_⟩
  · change reward r.base ∈ _
    unfold reward
    split <;> constructor <;> norm_num
  · intro i hi
    rw [p.left,p.left]
    exact scale_le (hn i hi).1
  · intro i hi
    rw [p.right,p.right]
    exact scale_le (hn i hi).2.1
  · intro i hi
    rw [p.left,p.right]
    exact ⟨scale_nn (hn i hi).2.2.1,scale_nn (hn i hi).2.2.2.1⟩
  · intro i hi
    obtain ⟨_,_,_,_,h0,h1,hw,hc',ho⟩ := hn i hi
    rw [p.left,p.right]
    refine ⟨⟨scale_nn h0,(div_le_one S_pos).mpr (Int.cast_le.mpr h1)⟩,
      ⟨scale_nn hw,?_⟩,scale_nn ho⟩
    have he : (p.weight i:ℝ)*S*S ≤ ((S:ℝ)-p.ratio i)*p.d.L (i+1)*p.d.U (i+1) := by
      exact_mod_cast hc'
    have hp := S_pos
    unfold scaled
    field_simp
    linarith only [he]
  · intro j hj i hl hu
    rw [p.ell,p.ell]
    exact charges hc j hj i hl hu
  · intro j hj k hl hk
    exact bound (hb j hj) hl hk

end Sharp.Windows.Strip.Input
