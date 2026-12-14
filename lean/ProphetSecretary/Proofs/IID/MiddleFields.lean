module

public import ProphetSecretary.Proofs.IID.MiddleFieldsEval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Any pair of certified solutions of the normalized fields gives
the two arcs, including strict positivity of the delayed numerator. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Middle.Fields

variable {l : ℝ} {x : ℝ → Fin 4 → ℝ} {y : ℝ → Fin 7 → ℝ}

private theorem fixed {n : ℕ} {u : ℝ → Fin n → ℝ} {F : Fin n → Expr n} {i : Fin n}
    (hu : Solves F u) (hz : F i = .num 0) (h0 : u 0 i = l)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : u t i = l := by
  rcases ht.1.eq_or_lt with he|hp
  · rw [← he,h0]
  have hd (s) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun z => u z i) 0 (Icc 0 1) s := by
    have hh := hasDerivWithinAt_pi.mp (hu s hs) i
    simp only [hz,Expr.eval,Q.val_zero] at hh
    exact hh
  have hc : ContinuousOn (fun z => u z i) (Icc 0 t) := fun s hs =>
    (hd s ⟨hs.1,hs.2.trans ht.2⟩).continuousWithinAt.mono (Icc_subset_Icc_right ht.2)
  have he (s) (hs : s ∈ Ioo (0:ℝ) t) : HasDerivAt (fun z => u z i) 0 s :=
    (hd s ⟨hs.1.le,hs.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  obtain ⟨s,_,hg⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) hp hc he
  rw [eq_div_iff (sub_pos.mpr hp).ne',zero_mul,h0] at hg
  exact sub_eq_zero.mp hg.symm

private theorem speed_pos {t p : ℝ} (hl : l ≤ 0.55) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : p ≤ 0.5) : 0 < δ*lower*exp (-(l-δ+δ*t)) - σ' t*p := by
  have he : 0.45 ≤ exp (-(l-δ+δ*t)) := by
    refine le_trans ?_ (add_one_le_exp _)
    linarith only [hl,mul_le_of_le_one_right δ_pos.le ht.2]
  have hσ := σ'_bounds ht
  apply sub_pos.mpr
  calc
    σ' t*p ≤ 1.1*τ*0.5 := (mul_le_mul_of_nonneg_left hp hσ.1.le).trans
      (mul_le_mul_of_nonneg_right hσ.2 (by norm_num))
    _ < δ*lower*0.45 := by norm_num [δ,τ,lower]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (mul_nonneg δ_pos.le (by norm_num [lower]))

theorem arcs (hl : l ∈ Icc 0.30 0.55) (hx : Solves first x) (hy : Solves second y)
    (hi : x 0 = ![l,0,1,0]) (hj : y 0 = ![l,x 1 1,x 1 2,x 1 3,0,1,0])
    (hr : ∀ t ∈ Icc (0:ℝ) 1, x t 1 < 1 ∧ 0 < x t 2)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, y t 1 < 1 ∧ 0 < y t 2 ∧ y t 6 ≤ 0.5)
    (hsep : τ < x 1 1) (hu : χ l (y 1 1) (y 1 2) < 1) :
    ∃ a : Arcs l, a.T₂ 1 = y 1 1 ∧ a.k₂ 1 = y 1 2 ∧ a.Z₂ 1 = y 1 3 := by
  have rx : ∀ t ∈ Icc (0:ℝ) 1, x t 0 = l :=
    fixed hx (i := 0) rfl (by rw [hi]; rfl)
  have ry : ∀ t ∈ Icc (0:ℝ) 1, y t 0 = l :=
    fixed hy (i := 0) rfl (by rw [hj]; rfl)
  refine ⟨{
    T₁ := fun t => x t 1
    k₁ := fun t => x t 2
    Z₁ := fun t => x t 3
    T₂ := fun t => y t 1
    k₂ := fun t => y t 2
    Z₂ := fun t => y t 3
    B := fun t => y t 4
    K := fun t => y t 5
    P := fun t => y t 6
    cp := sub_pos.mpr ((by norm_num [δ] : δ < 0.30).trans_le hl.1)
    T₀ := by rw [hi]; rfl
    k₀ := by rw [hi]; rfl
    Z₀ := by rw [hi]; rfl
    Tjoin := by rw [hj]; rfl
    kjoin := by rw [hj]; rfl
    Zjoin := by rw [hj]; rfl
    B₀ := by rw [hj]; rfl
    K₀ := by rw [hj]; rfl
    P₀ := by rw [hj]; rfl
    first := ?_
    second := ?_
    first_range := hr
    second_range := fun t ht => ⟨(hs t ht).1,(hs t ht).2.1⟩
    speed := fun t ht => speed_pos hl.2 (Ioo_subset_Icc_self ht)
      (hs t (Ioo_subset_Icc_self ht)).2.2
    sep := hsep
    χu := hu
  },rfl,rfl,rfl⟩
  · intro t ht
    have hd := hx t ht
    rw [eval_first,rx t ht] at hd
    have hh := hasDerivWithinAt_pi.mp hd
    exact ⟨hh 1,hh 2,hh 3⟩
  · intro t ht
    have hd := hy t ht
    rw [eval_second,ry t ht] at hd
    have hh := hasDerivWithinAt_pi.mp hd
    exact ⟨hh 1,hh 2,hh 3,hh 4,hh 5,hh 6⟩

end Sharp.IID.Middle.Fields
