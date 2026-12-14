module

public import ProphetSecretary.Proofs.Windows.StripKernelResidual
public import ProphetSecretary.Proofs.Windows.StripMomentWords
public import ProphetSecretary.Proofs.Windows.StripMomentCheck
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Each anchor is evaluated once at two probability endpoints.
The lower moments discard terms above order six in the strip coordinate.
The upper moment collects their mass at order six. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.PackedMoment.Lanes
open Polynomial Finset PackedPolynomial Truncate
open Sharp.Windows.StripDP.Kernel
set_option exponentiation.threshold 8192
set_option maxHeartbeats 1500000

def encoded (l r m : ℕ) : Poly.Moments ℕ :=
  let v := raw l r m
  ⟨word v 0,word v 1,word v 2⟩

def estimates (l r m : ℕ) (u : ℝ) : Poly.Moments ℝ :=
  ⟨atUnit (hom (ordinary l r (t m)).coeff) 6 u,
   atUnit (hom (ordinary l r (a m)).coeff) 6 u,
   atUnit (hom (upper (ordinary l r (c m)))) 6 u⟩

variable {l r m : ℕ} {u : ℝ}

theorem matches_word (hl : Valid l r) (m : ℕ) (u : ℝ) :
    Poly.Match (encoded l r m) u (estimates l r m u) :=
  ⟨(reps hl m u).1,(reps hl m u).2.1,(reps hl m u).2.2⟩

theorem signs {z : Poly.Strip} {p q : ℕ} (hl : Valid z.l z.r) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hc : Poly.check z (encoded z.l z.r p) (encoded z.l z.r q) = true) :
    Poly.Cleared z (estimates z.l z.r p u) (estimates z.l z.r q u) u :=
  Poly.sound hu (matches_word hl p u) (matches_word hl q u) hc

private theorem estimates_bound (p : ℕ[X]) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    atUnit (hom p.coeff) 6 u ≤ Truncate.value u p ∧
    Truncate.value u p ≤ atUnit (hom (upper p)) 6 u := by
  rcases hu.2.eq_or_lt with rfl|h
  · have he : Truncate.value 1 p = ((p.eval (1:ℕ) : ℕ):ℝ) := by
      change p.eval₂ (Nat.castRingHom ℝ) 1 = _
      rw [eval₂_eq_sum_range,eval_eq_sum_range]
      simp
    rw [atUnit,atUnit,ite_eq_left rfl,ite_eq_left rfl,he,(endpoint p).2]
    exact ⟨Nat.cast_le.mpr (endpoint p).1,le_rfl⟩
  · rw [atUnit,atUnit,ite_eq_right h.ne,ite_eq_right h.ne]
    exact hom_bounds p hu.1 h

private theorem scaled {j : ℕ} (hj : j ≤ 24) (A x : ℝ) :
    (A*1000^(24-j))*x^j/10^81 = A/1000000000*(x/1000)^j := by
  rw [div_pow]
  have h : (1000:ℝ)^(24-j)*1000^j = 1000^24 := by
    rw [← pow_add,Nat.sub_add_cancel hj]
  field_simp
  linear_combination A*x^j*1000000000*h

def base (l r : ℕ) (u : ℝ) := (((l-1:ℕ):ℝ)+((r-l:ℕ):ℝ)*u)/1000

theorem base_eq (hl : Valid l r) (u : ℝ) :
    base l r u = Poly.lin u (l-1) (r-1)/1000 := by
  have hr := hl.1.trans hl.2.1
  rw [base,Poly.lin,Nat.cast_sub hl.1,Nat.cast_sub hl.2.1,Nat.cast_sub hr]
  ring

theorem exactT (l r m : ℕ) (u : ℝ) :
    Truncate.value u (ordinary l r (t m))/10^81 = polyT 24 (lowerT m) (base l r u) := by
  rw [value_ordinary,Finset.sum_div,polyT]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [t,lowerT,base,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact scaled (Nat.le_of_lt_succ (mem_range.mp hj)) _ _

theorem exactA (l r m : ℕ) (u : ℝ) :
    Truncate.value u (ordinary l r (a m))/10^81 = polyA 24 (lowerT m) (base l r u) := by
  rw [value_ordinary,Finset.sum_div,polyA]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [a,t,lowerT,base,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  rw [← mul_div_assoc,← scaled (Nat.le_of_lt_succ (mem_range.mp hj))]
  ring

theorem exactC (l r m : ℕ) (u : ℝ) :
    Truncate.value u (ordinary l r (c m))/10^81 = polyC 24 (upperQ m) (base l r u) := by
  rw [value_ordinary,Finset.sum_div,polyC]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [c,upperQ,base,Anchor.weight,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_add,Nat.cast_one,Nat.cast_ite]
  rw [← mul_div_assoc,← scaled (Nat.le_of_lt_succ (mem_range.mp hj))]
  ring

open Strip StripChord Strip.GridCost Single

theorem anchor_bounds {s : Receipt} {p : Input} {row : Row} {n i : ℕ}
    (ha : (p.full row).valid) (h0 : s.header = true) (hc : Span (s.check p) 0 n)
    (hi : i ≤ n) (hy : i ≤ 4000) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hm : base l r u * s.P i ≤ 6400000000000) :
    let a := p.full row
    let Y := a.t i
    let b := base l r u
    let F := estimates l r (s.q i) u
    Positive a.p.L b Y ∧ F.t/10^81 ≤ theta a b Y ∧
    F.a/10^81 ≤ mass a.p.L b Y ∧ moment a.p a.p.L b Y ≤ F.c/10^81 := by
  have hb : 0 ≤ base l r u := by have := hu.1; unfold base; positivity
  obtain ⟨hp,ht,ha',hc'⟩ := Receipt.anchor ha h0 hc hi hy hb hm
  have h₁ := (estimates_bound (ordinary l r (t (s.q i))) hu).1
  have h₂ := (estimates_bound (ordinary l r (a (s.q i))) hu).1
  have h₃ := (estimates_bound (ordinary l r (c (s.q i))) hu).2
  rw [← exactT] at ht
  rw [← exactA] at ha'
  rw [← exactC] at hc'
  have hy' : 0 ≤ (10:ℝ)^81 := by positivity
  exact ⟨hp,(div_le_div_of_nonneg_right h₁ hy').trans ht,
    (div_le_div_of_nonneg_right h₂ hy').trans ha',hc'.trans (div_le_div_of_nonneg_right h₃ hy')⟩

end Sharp.Windows.StripDP.PackedMoment.Lanes
