module

public import ProphetSecretary.Proofs.FO.SmallCheckDefs
public import ProphetSecretary.Proofs.FO.Small

/-! Groups of slack bins in the numerical proof of free-order.tex:1990–2042.
For a group [a,b] the subtracted slack is rounded down to e_a and the
columns use e_(b+1). Both changes only increase the final upper bound. -/

@[expose] public section
open Real Set

namespace Sharp.FO.Small.Env

def uppers : Finset ℕ := {11, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 31, 35, 42, 57, 101, 254, 255}

def upper (k : ℕ) :=
  if k ≤ 11 then 11 else
  if k ≤ 14 then 14 else
  if k ≤ 16 then 16 else
  if k ≤ 17 then 17 else
  if k ≤ 18 then 18 else
  if k ≤ 19 then 19 else
  if k ≤ 20 then 20 else
  if k ≤ 21 then 21 else
  if k ≤ 22 then 22 else
  if k ≤ 23 then 23 else
  if k ≤ 24 then 24 else
  if k ≤ 25 then 25 else
  if k ≤ 26 then 26 else
  if k ≤ 27 then 27 else
  if k ≤ 29 then 29 else
  if k ≤ 31 then 31 else
  if k ≤ 35 then 35 else
  if k ≤ 42 then 42 else
  if k ≤ 57 then 57 else
  if k ≤ 101 then 101 else
  if k ≤ 254 then 254 else
  255

def lower (b : ℕ) :=
  if b = 11 then 0 else
  if b = 14 then 12 else
  if b = 16 then 15 else
  if b = 29 then 28 else
  if b = 31 then 30 else
  if b = 35 then 32 else
  if b = 42 then 36 else
  if b = 57 then 43 else
  if b = 101 then 58 else
  if b = 254 then 102 else
  b

/-- Each column stores the shortfall below one in units of 1/S.
The implicit high digits equal zero for the inactive columns. -/
def read (data j : ℕ) := S - ((data >>> (68*(j-1))) % (2^68))

def index (best i : ℕ) := (best >>> (12*i)) % (2^12)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
lemma group_check : ∀ k : Fin 256, upper k.val ∈ uppers ∧ upper k.val < N ∧
    lower (upper k.val) ≤ k.val ∧ k.val ≤ upper k.val := by decide +kernel

lemma edge_mono : Monotone (edge N) := fun _ _ h =>
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((node_strict (by decide : 0 < N)).monotone h) (by norm_num)) (by norm_num)

lemma upper_spec (k : ℕ) (hk : k < N) : upper k ∈ uppers ∧ upper k < N ∧
    edge N (lower (upper k)) ≤ edge N k ∧ edge N (k+1) ≤ edge N (upper k+1) := by
  obtain ⟨hm,hu,hl,hk'⟩ := group_check ⟨k,hk⟩
  exact ⟨hm,hu,edge_mono hl,edge_mono (Nat.succ_le_succ hk')⟩

end Sharp.FO.Small.Env
