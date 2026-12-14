module

public import ProphetSecretary.Proofs.FO.LargeLogDefs

@[expose] public section

namespace Sharp.FO.Large

/-- Only during table verification, stop as soon as every remaining
division is known to return zero. -/
def short (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, k, v => if v < k then 0 else v/k + short x n (k+1) (v*x/scale)

theorem terms_zero {x : ℕ} (hx : x ≤ scale) (n k v : ℕ) (hv : v < k) :
    Quad.terms x n k v = 0 := by
  induction n generalizing k v with
  | zero => rfl
  | succ n ih =>
    rw [Quad.terms, Nat.div_eq_of_lt hv, zero_add]
    apply ih
    have hh : v*x/Quad.S ≤ v := by
      exact (Nat.div_le_div_right (Nat.mul_le_mul_left v hx)).trans
        (le_of_eq (Nat.mul_div_cancel _ (by decide : 0 < scale)))
    omega

theorem short_eq {x : ℕ} (hx : x ≤ scale) (n k v : ℕ) :
    short x n k v = Quad.terms x n k v := by
  induction n generalizing k v with
  | zero => rfl
  | succ n ih =>
    rw [short]
    split
    next hv => exact (terms_zero hx _ _ _ hv).symm
    next => rw [Quad.terms, ih]; rfl

private def valid (i : ℕ) := lookup i = short (i*step) 1200 1 (i*step)

private theorem extend {a n : ℕ} (h : ∀ i < a, valid i)
    (b : ∀ j ∈ List.range n, valid (a+j)) : ∀ i < a+n, valid i := by
  intro i hi
  by_cases hl : i < a
  · exact h i hl
  · simpa only [Nat.add_sub_of_le (le_of_not_gt hl)] using
      b (i-a) (List.mem_range.mpr (by omega))

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
private theorem block0 : ∀ j ∈ List.range 32, valid (0+j) := by
  unfold valid
  decide +kernel
private theorem block1 : ∀ j ∈ List.range 32, valid (32+j) := by
  unfold valid
  decide +kernel
private theorem block2 : ∀ j ∈ List.range 32, valid (64+j) := by
  unfold valid
  decide +kernel
private theorem block3 : ∀ j ∈ List.range 32, valid (96+j) := by
  unfold valid
  decide +kernel
private theorem block4 : ∀ j ∈ List.range 32, valid (128+j) := by
  unfold valid
  decide +kernel
private theorem block5 : ∀ j ∈ List.range 32, valid (160+j) := by
  unfold valid
  decide +kernel
private theorem block6 : ∀ j ∈ List.range 32, valid (192+j) := by
  unfold valid
  decide +kernel
private theorem block7 : ∀ j ∈ List.range 32, valid (224+j) := by
  unfold valid
  decide +kernel
private theorem block8 : ∀ j ∈ List.range 32, valid (256+j) := by
  unfold valid
  decide +kernel
private theorem block9 : ∀ j ∈ List.range 32, valid (288+j) := by
  unfold valid
  decide +kernel
private theorem block10 : ∀ j ∈ List.range 32, valid (320+j) := by
  unfold valid
  decide +kernel
private theorem block11 : ∀ j ∈ List.range 32, valid (352+j) := by
  unfold valid
  decide +kernel
private theorem block12 : ∀ j ∈ List.range 32, valid (384+j) := by
  unfold valid
  decide +kernel
private theorem block13 : ∀ j ∈ List.range 32, valid (416+j) := by
  unfold valid
  decide +kernel
private theorem block14 : ∀ j ∈ List.range 32, valid (448+j) := by
  unfold valid
  decide +kernel
private theorem block15 : ∀ j ∈ List.range 32, valid (480+j) := by
  unfold valid
  decide +kernel
private theorem block16 : ∀ j ∈ List.range 32, valid (512+j) := by
  unfold valid
  decide +kernel
private theorem block17 : ∀ j ∈ List.range 32, valid (544+j) := by
  unfold valid
  decide +kernel
private theorem block18 : ∀ j ∈ List.range 32, valid (576+j) := by
  unfold valid
  decide +kernel
private theorem block19 : ∀ j ∈ List.range 32, valid (608+j) := by
  unfold valid
  decide +kernel
private theorem block20 : ∀ j ∈ List.range 32, valid (640+j) := by
  unfold valid
  decide +kernel
private theorem block21 : ∀ j ∈ List.range 32, valid (672+j) := by
  unfold valid
  decide +kernel
private theorem block22 : ∀ j ∈ List.range 32, valid (704+j) := by
  unfold valid
  decide +kernel
private theorem block23 : ∀ j ∈ List.range 32, valid (736+j) := by
  unfold valid
  decide +kernel
private theorem block24 : ∀ j ∈ List.range 32, valid (768+j) := by
  unfold valid
  decide +kernel
private theorem block25 : ∀ j ∈ List.range 32, valid (800+j) := by
  unfold valid
  decide +kernel
private theorem block26 : ∀ j ∈ List.range 32, valid (832+j) := by
  unfold valid
  decide +kernel
private theorem block27 : ∀ j ∈ List.range 32, valid (864+j) := by
  unfold valid
  decide +kernel
private theorem block28 : ∀ j ∈ List.range 32, valid (896+j) := by
  unfold valid
  decide +kernel
private theorem block29 : ∀ j ∈ List.range 13, valid (928+j) := by
  unfold valid
  decide +kernel

theorem lookup_eq {i : ℕ} (hi : i ≤ 940) :
    lookup i = Quad.terms (i*step) 1200 1 (i*step) := by
  have h : ∀ j < 0, valid j := by omega
  have h := extend h block0
  have h := extend h block1
  have h := extend h block2
  have h := extend h block3
  have h := extend h block4
  have h := extend h block5
  have h := extend h block6
  have h := extend h block7
  have h := extend h block8
  have h := extend h block9
  have h := extend h block10
  have h := extend h block11
  have h := extend h block12
  have h := extend h block13
  have h := extend h block14
  have h := extend h block15
  have h := extend h block16
  have h := extend h block17
  have h := extend h block18
  have h := extend h block19
  have h := extend h block20
  have h := extend h block21
  have h := extend h block22
  have h := extend h block23
  have h := extend h block24
  have h := extend h block25
  have h := extend h block26
  have h := extend h block27
  have h := extend h block28
  have h := extend h block29
  have hh := h i (by change i < 941; omega)
  unfold valid at hh
  exact hh.trans (short_eq (by unfold step scale; norm_num; omega) _ _ _)

end Sharp.FO.Large
