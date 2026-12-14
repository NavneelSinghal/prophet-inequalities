module

public import ProphetSecretary.Proofs.Windows.Grid
import all ProphetSecretary.Proofs.Windows.DP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two endpoint comparisons behind the strip recurrence.

The arrays are in the units of the undiscounted sum in Test.dp, after
undoing the integer scales in tools/window_strip_dp.cpp. Write Bᵢ for the
sum of the earlier weights. At fixed probability x the affine potential
is A − (r−x) Bᵢ F. The horizontal checks compare adjacent probabilities
at r equal to the larger probability and at r = 1. In a forced prefix
there are no such checks below the only permitted choice. -/

@[expose] public section
noncomputable section
open Set
namespace Sharp.Windows.StripDP

abbrev Table := ℕ → ℕ → ℝ

def value (a : Test) (A F : Table) (i j : ℕ) (r : ℝ) :=
  A i j - (r - a.u j) * a.earlier i * F i j

/-- The two vertical checks at x and 1, with the change in mean already
cancelled. Their common charge is the charge for this one time cell. -/
def Vertical (a : Test) (D : Bool) (A F : Table) (i j : ℕ) : Prop :=
  A (i+1) j + a.charge D i j ≤ A i j ∧
  A (i+1) j + a.charge D i j +
    (1-a.u j)*a.earlier i*(F i j-F (i+1) j-a.debit i j) ≤ A i j

/-- The horizontal checks with the larger index written as j+1. -/
def Horizontal (a : Test) (A F : Table) (i j : ℕ) : Prop :=
  A i j - (a.u (j+1)-a.u j)*a.earlier i*F i j ≤ A i (j+1) ∧
  A i j - (1-a.u j)*a.earlier i*F i j ≤
    A i (j+1) - (1-a.u (j+1))*a.earlier i*F i (j+1)

variable {a : Test} {A F : Table} {D : Bool} {i j k : ℕ} {bound r : ℝ}

private theorem affine (a : Test) (A F : Table) (i j : ℕ) (hr : r ∈ Icc (a.u j) 1) :
    value a A F i j r = value a A F i j (a.u j) +
      (r-a.u j)/(1-a.u j)*(value a A F i j 1-value a A F i j (a.u j)) := by
  rcases (hr.1.trans hr.2).eq_or_lt with he|hl
  · have := hr.2.antisymm (he ▸ hr.1)
    simp [this,he]
  · have hn := (sub_pos.mpr hl).ne'
    unfold value
    field_simp
    ring

theorem Horizontal.compare (hh : Horizontal a A F i j) (hr : r ∈ Icc (a.u (j+1)) 1) :
    value a A F i j r ≤ value a A F i (j+1) r := by
  obtain ⟨hl,hu⟩ := hh
  unfold value
  rcases le_total (a.earlier i * F i j) (a.earlier i * F i (j+1)) with h|h
  · linarith only [hu,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr.2)]
  · linarith only [hl,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr.1)]

theorem Vertical.compare (hv : Vertical a D A F i j) (h : a.valid) (hi : i < a.m)
    (hr : r ∈ Icc (a.u j) 1) :
    a.charge D i j - a.debit i j * a.earlier i * (r-a.u j) +
      value a A F (i+1) j (a.nextMean i (a.u j) r) ≤ value a A F i j r := by
  have he : (a.nextMean i (a.u j) r - a.u j)*a.earlier (i+1) =
      (r-a.u j)*a.earlier i := by
    have hs := Test.next_sum (a := a) ⟨h⟩ hi (a.u j) r
    have hb : a.earlier (i+1) = a.earlier i + a.b i := Finset.sum_range_succ _ _
    rw [hb] at hs ⊢
    linarith only [hs]
  unfold value
  rw [he]
  let d := a.earlier i*(F i j-F (i+1) j-a.debit i j)
  rcases le_total 0 d with hd|hd
  · have hx := mul_le_mul_of_nonneg_right hr.2 hd
    unfold d at hx
    linarith only [hv.2,hx]
  · have hx := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.1) hd
    unfold d at hx
    linarith only [hv.1,hx]

/-- From checked rows to the full Bellman inequalities. Horizontal checks
are needed from each permitted choice to the last column, including the
extension above the cap at fixed incoming mean. -/
theorem dp (h : a.valid)
    (terminal : ∀ j ≤ a.n, A a.m j = 0 ∧ F a.m j = 0)
    (vertical : ∀ i < a.m, ∀ k, a.permit D i k → Vertical a D A F i k)
    (horizontal : ∀ i < a.m, ∀ j < a.n, (∃ k ≤ j, a.permit D i k) → Horizontal a A F i j)
    (initial : A 0 a.n / a.m ≤ bound) : a.dp D bound := by
  have ha : Grid.Valid a := ⟨h⟩
  refine ⟨value a A F,fun i _ j _ r hr => affine a A F i j hr,?_,?_,?_⟩
  · intro j hj r _
    simp [value,(terminal j hj).1,(terminal j hj).2]
  · intro i hi j hj k hk hp r hr
    refine le_trans ((vertical i hi k hp).compare h hi ⟨(ha.u_mono hk).trans hr.1,hr.2⟩) ?_
    induction j, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ j hk ih =>
      have hr' : r ∈ Icc (a.u j) 1 :=
        ⟨(ha.u_mono (Nat.le_succ j)).trans hr.1,hr.2⟩
      exact (ih (Nat.le_of_succ_le hj) hr').trans
        ((horizontal i hi j hj ⟨k,hk,hp⟩).compare hr)
  · simpa only [value,ha.u_end,sub_self,zero_mul,sub_zero] using initial

end Sharp.Windows.StripDP
