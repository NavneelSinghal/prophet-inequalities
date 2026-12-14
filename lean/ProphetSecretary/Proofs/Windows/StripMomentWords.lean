module

public import ProphetSecretary.Proofs.Windows.StripMomentHorner
import Mathlib.Tactic.Ring

/-! The final adjustment of the third moment and the change to 768-bit
lanes for homogeneous polynomial comparisons. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.PackedMoment.Lanes
open Polynomial Finset PackedOrder PackedPolynomial Truncate
set_option exponentiation.threshold 8192

/-- The two multipliers on the extracted 40-bit fields in the unrolled
checker inject the three constant coefficients for this Horner step. -/
theorem input_word (m j : ℕ) :
    let w := m >>> (80*j)
    let b := 1000^(24-j)
    let ta := (w &&& (2^40-1)) * (b*(1+(j+1)*R^8))
    let cc := ((w >>> 40) &&& (2^40-1)) * (b*(j+1)*(if j = 24 then 6 else 1))
    ta + (cc <<< 5120) = join (t m j) (a m j) (c m j) ∧ cc = c m j := by
  have ht (i : ℕ) : (m >>> i) &&& (2^40-1) = read40 m i := rfl
  dsimp only
  rw [← Nat.shiftRight_add,ht,ht,Nat.shiftLeft_eq,show 2^5120 = R^16 by rfl]
  unfold join a t c
  constructor <;> ring

def raw (l r m : ℕ) :=
  let v := loop l r 25 (t m) (a m) (c m)
  let cs := Nat.shiftRight v 5120
  let d := Nat.sub (scalar r 25 (c m)) (Nat.mod cs (R-1))
  Nat.add v (Nat.shiftLeft d 7040)

def corrected (f : ℕ[X]) := cut f + Polynomial.C (tail f)*X^6

theorem corrected_coeff (f : ℕ[X]) {i : ℕ} (hi : i ≤ 6) :
    (corrected f).coeff i = upper f i := by
  rw [corrected,coeff_add,coeff_cut _ hi,coeff_C_mul_X_pow,upper]

theorem corrected_degree (f : ℕ[X]) : (corrected f).natDegree ≤ 6 := by
  exact natDegree_add_le_of_degree_le (cut_degree _) (natDegree_mul_le.trans (by simp))

theorem corrected_mass (f : ℕ[X]) : (corrected f).eval 1 = f.eval 1 := by
  rw [corrected,eval_add,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,mass]

variable {l r : ℕ}

private theorem cut_bound (hl : Valid l r) {f : ℕ → ℕ} (hf : Small 25 f) :
    (cut (ordinary l r f)).eval 1 ≤ 2^294 :=
  (le_of_add_le_left (mass _).le).trans (ordinary_bound hl hf)

private theorem add_tail (f : ℕ[X]) (x y : ℕ) :
    join x y ((cut f).eval R) + tail f * 2^7040 =
      join x y ((corrected f).eval R) := by
  rw [corrected,eval_add,eval_mul,eval_C,eval_pow,eval_X,show 2^7040 = R^22 by rfl]
  unfold join
  ring

theorem raw_eq (hl : Valid l r) (m : ℕ) :
    raw l r m =
      join ((cut (ordinary l r (t m))).eval R)
        ((cut (ordinary l r (a m))).eval R)
        ((corrected (ordinary l r (c m))).eval R) := by
  obtain ⟨ht,ha,hc⟩ := inputs m
  have hb (f : ℕ → ℕ) (hf : Small 25 f) : (cut (ordinary l r f)).eval R < R^8 :=
    (eval_lt (cut_degree _) ((cut_bound hl hf).trans_lt (by decide : 2^294 < R))).trans
      (by decide : R^7 < R^8)
  unfold raw
  simp only [Nat.shiftRight_eq',Nat.shiftLeft_eq',Nat.shiftLeft_eq,
    show ∀ x y, Nat.add x y = x+y from fun _ _ => rfl,
    show ∀ x y, Nat.sub x y = x-y from fun _ _ => rfl,
    show ∀ x y, Nat.mod x y = x%y from fun _ _ => rfl]
  rw [loop_eq hl le_rfl ht ha hc,horner_eq,horner_eq,horner_eq,
    top_group _ (hb _ ht) (hb _ ha),
    mod_mass ((cut_bound hl hc).trans_lt (by decide : 2^294 < R-1))]
  have he : scalar r 25 (c m) = (ordinary l r (c m)).eval 1 :=
    scalar_eq hl.1 hl.2.1 _ _
  rw [he]
  exact add_tail _ _ _

theorem digits (hl : Valid l r) (m : ℕ) {i : ℕ} (hi : i ≤ 6) :
    digit (raw l r m) 320 i = (ordinary l r (t m)).coeff i ∧
    digit (raw l r m) 320 (i+8) = (ordinary l r (a m)).coeff i ∧
    digit (raw l r m) 320 (i+16) = upper (ordinary l r (c m)) i := by
  obtain ⟨ht,ha,hc⟩ := inputs m
  have hb : 2^294 < R := by decide
  have hu : (corrected (ordinary l r (c m))).eval 1 < R := by
    rw [corrected_mass]
    exact (ordinary_bound hl hc).trans_lt hb
  rw [raw_eq hl m]
  have hs := read_groups (cut_degree _) (cut_degree _) (corrected_degree _)
    ((cut_bound hl ht).trans_lt hb) ((cut_bound hl ha).trans_lt hb) hu hi
  rw [← coeff_cut _ hi,← coeff_cut (ordinary l r (a m)) hi,
    ← corrected_coeff (ordinary l r (c m)) hi]
  exact hs

def word (data j : ℕ) :=
  ∑ i ∈ range 7, (digit data 320 (i+8*j) * (1+2^768)^(6-i)) <<< (768*i)

theorem word_eval (data j : ℕ) (b : ℕ → ℕ)
    (hb : ∀ i ≤ 6, digit data 320 (i+8*j) = b i) :
    word data j = (hom b).eval (2^768) := by
  rw [word,hom,eval_finsetSum]
  refine sum_congr rfl fun i hi => ?_
  rw [hb i (Nat.le_of_lt_succ (mem_range.mp hi)),Nat.shiftLeft_eq,pow_mul 2 768 i,
    eval_mul,eval_mul,eval_C,eval_pow,eval_X,eval_pow,eval_add,eval_one,eval_X,mul_right_comm]

theorem word_rep (data j : ℕ) (b : ℕ → ℕ) (u : ℝ)
    (hb : ∀ i ≤ 6, digit data 320 (i+8*j) = b i) (hs : ∑ i ∈ range 7, b i ≤ 2^294) :
    Rep 767 6 (2^305) (word data j) u (atUnit (hom b) 6 u) := by
  refine ⟨hom b,hom_degree b,?_,(word_eval data j b hb).symm,rfl⟩
  rw [hom,eval_finsetSum]
  calc
    _ ≤ (∑ i ∈ range 7, b i) * 2^6 := by
      rw [Finset.sum_mul]
      apply sum_le_sum
      intro i _
      rw [eval_mul,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,
        eval_pow,eval_add,eval_one,eval_X,one_add_one_eq_two]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    _ ≤ _ := (Nat.mul_le_mul_right _ hs).trans (by decide)

theorem reps (hl : Valid l r) (m : ℕ) (u : ℝ) :
    let data := raw l r m
    Rep 767 6 (2^305) (word data 0) u (atUnit (hom (ordinary l r (t m)).coeff) 6 u) ∧
    Rep 767 6 (2^305) (word data 1) u (atUnit (hom (ordinary l r (a m)).coeff) 6 u) ∧
    Rep 767 6 (2^305) (word data 2) u (atUnit (hom (upper (ordinary l r (c m)))) 6 u) := by
  obtain ⟨ht,ha,hc⟩ := inputs m
  refine ⟨word_rep _ _ _ _ (fun i hi => (digits hl m hi).1) ?_,
    word_rep _ _ _ _ (fun i hi => (digits hl m hi).2.1) ?_,
    word_rep _ _ _ _ (fun i hi => (digits hl m hi).2.2) ?_⟩
  · rw [← eval_cut]
    exact cut_bound hl ht
  · rw [← eval_cut]
    exact cut_bound hl ha
  · rw [← hom_top,(endpoint _).2]
    exact ordinary_bound hl hc

end Sharp.Windows.StripDP.PackedMoment.Lanes
