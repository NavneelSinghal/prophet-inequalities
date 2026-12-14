module

public import ProphetSecretary.Proofs.Windows.StripPrefixCheck

/-! Tabulate the integer prefix sums used in the three quadrature tests.
The kernel checks successive differences in batches. Each quadrature test
then needs only a fixed number of table entries, even near the last node. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.Strip.GridCost
open StripChord StripDP

/-- The entries at node `k` sum the terms with indices strictly below `k`.
`L` adds pairs of adjacent ordinates. `A` and `C` end at the left cut,
and the remaining three columns end at the right cut. -/
structure PrefixReceipt where
  W : ℕ → ℤ
  L : ℕ → ℤ
  A : ℕ → ℤ
  B : ℕ → ℤ
  C : ℕ → ℤ

namespace PrefixReceipt

def step (s : PrefixReceipt) (p : Input) (v : Bracket) (k : ℕ) := decide (
  s.W (k+1) = s.W k + p.weight k ∧
  s.L (k+1) = s.L k + (p.d.L k + p.d.L (k+1)) ∧
  s.B (k+1) = s.B k + v.b k ∧
  (k < v.i → s.A (k+1) = s.A k + v.a k ∧ s.C (k+1) = s.C k + v.c k))

def zAt (s : PrefixReceipt) (j k : ℕ) : ℚ :=
  1 - ((s.L j - s.L k : ℤ) : ℚ)/(8000*S)

def midAt (s : PrefixReceipt) (p : Input) (j k : ℕ) : ℚ :=
  1 - ((4*(s.L j - s.L k) - 3*p.d.L k - p.d.L (k+1) : ℤ) : ℚ)/(32000*S)

def heightAt (s : PrefixReceipt) (j : ℕ) : ℚ := (s.W j : ℚ)/(4000*S)

def middleAt (s : PrefixReceipt) (p : Input) (k : ℕ) : ℚ :=
  ((2*s.W k + p.weight k : ℤ) : ℚ)/(8000*S)

def ok (s : PrefixReceipt) (p : Input) (v : Bracket) (t : ℤ) := decide (
  s.W 0 = 0 ∧ s.L 0 = 0 ∧ s.A 0 = 0 ∧ s.B 0 = 0 ∧ s.C 0 = 0 ∧
  v.i ≤ v.j ∧ v.j ≤ 4000 ∧ 0 < s.zAt v.i 0 ∧
  (s.A v.i : ℚ)/(4000*S) ≤ star p ∧ star p ≤ (s.B v.j : ℚ)/(4000*S) ∧
  star p*s.heightAt v.j - (s.C v.i : ℚ)/(4000*S) ≤ (t:ℚ)/S)

def trapItem (s : PrefixReceipt) (_p : Input) (v : Bracket) (k : ℕ) :=
  decide ((1/s.zAt v.i k + 1/s.zAt v.i (k+1))/2 ≤ q v.a k)

def rectItem (s : PrefixReceipt) (p : Input) (v : Bracket) (k : ℕ) :=
  decide (q v.b k ≤ 1/s.midAt p v.j k)

def lossItem (s : PrefixReceipt) (p : Input) (v : Bracket) (k : ℕ) :=
  decide (q v.c k ≤ (s.heightAt v.j - s.middleAt p k)/s.midAt p v.i k)

private theorem sums {f w : ℕ → ℤ} {n : ℕ} (h₀ : f 0 = 0)
    (hs : ∀ k < n, f (k+1) = f k + w k) (k : ℕ) (hk : k ≤ n) :
    f k = subtotal w k := by
  induction k with
  | zero => exact h₀
  | succ k ih => rw [hs k hk, ih (Nat.le_of_succ_le hk), subtotal]

end PrefixReceipt

theorem prefix_receipt_bound {p : Input} {r : Row} {t : ℤ} {v : Bracket} {s : PrefixReceipt}
    (ha : (p.full r).valid) (h : s.ok p v t = true)
    (ht : Span (s.trapItem p v) 0 v.i)
    (hr : Span (s.rectItem p v) 0 v.j)
    (hl : Span (s.lossItem p v) 0 v.i)
    (hs : Span (s.step p v) 0 v.j) :
    PrefixTest (p.full r) ((t:ℝ)/S) := by
  obtain ⟨hw,hL,ha₀,hb₀,hc₀,hij,hj,hz,h₁,h₂,h₃⟩ := of_decide_eq_true h
  have step (k : ℕ) (hk : k < v.j) := of_decide_eq_true (hs k (Nat.zero_le _) hk)
  have W := PrefixReceipt.sums (w:=p.weight) (n:=v.j) hw (fun k hk => (step k hk).1)
  have L (k : ℕ) (hk : k ≤ v.j) : s.L k = pairSum p.d.L k :=
    PrefixReceipt.sums (w:=fun x => p.d.L x + p.d.L (x+1)) hL
      (fun x hx => (step x hx).2.1) k hk
  have left (k : ℕ) (hk : k < v.i) := (step k (hk.trans_le hij)).2.2.2 hk
  have A := PrefixReceipt.sums (w:=v.a) ha₀ (fun k hk => (left k hk).1) v.i (le_refl _)
  have B := PrefixReceipt.sums (w:=v.b) hb₀ (fun k hk => (step k hk).2.2.1) v.j (le_refl _)
  have C := PrefixReceipt.sums (w:=v.c) hc₀ (fun k hk => (left k hk).2) v.i (le_refl _)
  refine prefix_bound (v:=v) ha ?_ ?_ ?_ ?_
  · rw [PrefixReceipt.zAt,L v.i hij,L 0 (Nat.zero_le _)] at hz
    rw [A] at h₁
    rw [B] at h₂
    rw [PrefixReceipt.heightAt,W v.j (le_refl _),C] at h₃
    exact decide_eq_true ⟨hij,hj,hz,h₁,h₂,h₃⟩
  · intro k hk hki
    have h' := of_decide_eq_true (ht k hk hki)
    unfold PrefixReceipt.zAt at h'
    rw [L v.i hij,L k (hki.le.trans hij),L (k+1) (Nat.le_trans hki hij)] at h'
    exact decide_eq_true h'
  · intro k hk hkj
    have h' := of_decide_eq_true (hr k hk hkj)
    rw [PrefixReceipt.midAt,L v.j (le_refl _),L k hkj.le] at h'
    exact decide_eq_true h'
  · intro k hk hki
    have h' := of_decide_eq_true (hl k hk hki)
    have hkj := hki.le.trans hij
    rw [PrefixReceipt.heightAt,W v.j (le_refl _),PrefixReceipt.middleAt,W k hkj,
      PrefixReceipt.midAt,L v.i hij,L k hkj] at h'
    exact decide_eq_true h'

end Sharp.Windows.Strip.GridCost
