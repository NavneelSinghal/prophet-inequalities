module

public import ProphetSecretary.Proofs.Windows.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Backward recursion, win.tex 1079–1111. A feasible sequence follows one
branch of the recurrence at every cell. Its prefix charge plus the bound
for the remaining cells never increases. We keep the weighted sum identity
even at zero total weight, when the next mean equals the chosen value. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Test

variable {a : Test} {D : Bool} {b : ℝ} {v : ℕ → ℕ} {i : ℕ} {x r : ℝ}

private theorem earlier_nn (h : Grid.Valid a) (hi : i ≤ a.m) : 0 ≤ a.earlier i :=
  Finset.sum_nonneg fun _ hj => h.b_nonneg ((Finset.mem_range.mp hj).trans_le hi)

private theorem next_mem (h : Grid.Valid a) (hi : i < a.m) (hr : r ∈ Icc x 1) :
    a.nextMean i x r ∈ Icc x 1 := by
  have he := earlier_nn h hi.le
  have hb := h.b_nonneg hi
  unfold nextMean
  split
  · exact ⟨le_rfl,hr.1.trans hr.2⟩
  next hn =>
    have hp := lt_of_le_of_ne (add_nonneg he hb) (Ne.symm hn)
    have hd := sub_nonneg.mpr hr.1
    refine ⟨le_add_of_nonneg_right (div_nonneg (mul_nonneg hd he) hp.le),
      le_trans ?_ hr.2⟩
    rw [← le_sub_iff_add_le',div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb) hd

private theorem next_sum (h : Grid.Valid a) (hi : i < a.m) (x r : ℝ) :
    a.earlier (i+1) * a.nextMean i x r = a.earlier i*r + a.b i*x := by
  have he := earlier_nn h hi.le
  have hb := h.b_nonneg hi
  have hh : a.earlier (i+1) = a.earlier i + a.b i := Finset.sum_range_succ _ _
  rw [hh,nextMean]
  split
  next hz =>
    rw [show a.earlier i = 0 by linarith,show a.b i = 0 by linarith]
    ring
  next hn =>
    rw [mul_add,mul_div_cancel₀ _ hn]
    ring

private theorem earlier_debit (a : Test) (v : ℕ → ℕ) (D : Bool) (i : ℕ)
    (h : (∑ j ∈ Finset.range i, a.b j * a.u (v j)) = a.earlier i * r) :
    Grid.result a D v i =
      a.charge D i (v i) - a.debit i (v i) * a.earlier i * (r-a.u (v i)) := by
  simp only [Grid.result,mul_sub,Finset.sum_sub_distrib,h,← Finset.sum_mul]
  unfold earlier
  ring

theorem dp_bound (h : a.valid) (hd : a.dp D b) (hv : a.allowed D v) :
    a.total D v ≤ b := by
  have ha : Grid.Valid a := ⟨h⟩
  obtain ⟨R,_,hend,hstep,hinit⟩ := hd
  have invariant (i : ℕ) (hi : i ≤ a.m) :
      ∃ j ≤ a.n, ∃ r ∈ Icc (a.u j) 1,
        (i < a.m → v i ≤ j) ∧
        (∑ k ∈ Finset.range i, a.b k * a.u (v k)) = a.earlier i * r ∧
        (∑ k ∈ Finset.range i, Grid.result a D v k) + R i j r ≤ R 0 a.n 1 := by
    induction i with
    | zero =>
      refine ⟨a.n,le_rfl,1,⟨ha.u_end.le,le_rfl⟩,fun h0 => (hv.2 0 h0).1,?_⟩
      simp [earlier]
    | succ i ih =>
      have hi' : i < a.m := hi
      obtain ⟨j,hj,r,hr,hv',hs,hR⟩ := ih hi'.le
      have hk := hv' hi'
      have ht := hstep i hi' j hj (v i) hk (hv.2 i hi') r hr
      have hnext := next_mem ha hi' (show r ∈ Icc (a.u (v i)) 1 from
        ⟨(ha.u_mono hk).trans hr.1,hr.2⟩)
      refine ⟨v i,hk.trans hj,_,hnext,fun h' => hv.1 hi' h' (Nat.le_succ i),?_,?_⟩
      · rw [Finset.sum_range_succ,hs,next_sum ha hi']
      · rw [Finset.sum_range_succ,earlier_debit a v D i hs,add_assoc]
        exact (add_le_add le_rfl ht).trans hR
  obtain ⟨j,hj,r,hr,_,_,hp⟩ := invariant a.m le_rfl
  rw [hend j hj r hr,add_zero] at hp
  exact (div_le_div_of_nonneg_right hp ha.hm.le).trans hinit

end Sharp.Windows.Test
