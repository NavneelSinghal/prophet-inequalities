module

public import ProphetSecretary.Proofs.Fixed.DirectCheckGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss Rank

/-- Mark cells can use rounded endpoints. The certificate stores one
nonnegative loss bound for the whole closed cell. -/
structure Cells where
  n : ℕ
  edge : ℕ → ℝ
  loss : ℕ → ℝ
  width : ℝ
  first : edge 0 = 0
  last : edge n = 1
  ordered : ∀ i < n, edge i ≤ edge (i+1)
  mesh : ∀ i < n, edge (i+1) - edge i ≤ width
  nonneg : ∀ i < n, 0 ≤ loss i

namespace Cells
variable (c : Cells)

def band (i : ℕ) := Icc (c.edge i) (c.edge (i+1))
def D (x : ℝ) := ⨆ i : Fin c.n, if x ∈ c.band i then c.loss i else 0

theorem cover {x : ℝ} (hx : x ∈ unit) : ∃ i < c.n, x ∈ c.band i := by
  suffices hh : ∀ j ≤ c.n, x ≤ c.edge j → 0 < j → ∃ i < j, x ∈ c.band i by
    refine hh c.n le_rfl (c.last.symm ▸ hx.2) (Nat.pos_of_ne_zero ?_)
    exact fun hn => zero_ne_one (c.first.symm.trans ((congrArg c.edge hn.symm).trans c.last))
  intro j hj
  induction j with
  | zero => intro _ h; omega
  | succ j ih =>
    intro he _
    by_cases h : c.edge j ≤ x
    · exact ⟨j,Nat.lt_succ_self _,h,he⟩
    have hn : 0 < j := Nat.pos_of_ne_zero fun ht => by rw [ht,c.first] at h; exact h hx.1
    obtain ⟨i,hi,hu⟩ := ih (by omega) (le_of_not_ge h) hn
    exact ⟨i,by omega,hu⟩

theorem edge_mem {i : ℕ} (hi : i ≤ c.n) : c.edge i ∈ unit := by
  have hm : MonotoneOn c.edge (Icc 0 c.n) := by
    intro j hj k hk hjk
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      exact (ih ⟨Nat.zero_le _,Nat.le_of_succ_le hk.2⟩).trans (c.ordered k hk.2)
  have he : i ∈ Icc 0 c.n := ⟨Nat.zero_le _,hi⟩
  exact ⟨c.first.ge.trans (hm ⟨le_rfl,Nat.zero_le _⟩ he he.1),
    (hm he ⟨Nat.zero_le _,le_rfl⟩ hi).trans_eq c.last⟩

theorem le_D {i : ℕ} (hi : i < c.n) {x : ℝ} (hx : x ∈ c.band i) :
    c.loss i ≤ c.D x := by
  let f (i : Fin c.n) := if x ∈ c.band i then c.loss i else 0
  have hh := le_ciSup (Set.finite_range f).bddAbove (⟨i,hi⟩ : Fin c.n)
  simpa only [f,hx,ite_true,D] using hh

theorem D_nonneg (x : ℝ) (hx : x ∈ unit) : 0 ≤ c.D x := by
  obtain ⟨i,hi,hb⟩ := c.cover hx
  exact (c.nonneg i hi).trans (c.le_D hi hb)

theorem attained {x : ℝ} (hx : x ∈ unit) :
    ∃ i < c.n, x ∈ c.band i ∧ c.D x = c.loss i := by
  obtain ⟨j,hj,hxj⟩ := c.cover hx
  have : Nonempty (Fin c.n) := ⟨⟨j,hj⟩⟩
  let f (i : Fin c.n) := if x ∈ c.band i then c.loss i else 0
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hh : c.D x ≤ f i := ciSup_le fun k => hi k (Finset.mem_univ _)
  by_cases hb : x ∈ c.band i
  · exact ⟨i,i.2,hb,le_antisymm (hh.trans_eq (ite_eq_left hb)) (c.le_D i.2 hb)⟩
  · exact ⟨j,hj,hxj,le_antisymm ((hh.trans_eq (ite_eq_right hb)).trans
      (c.nonneg j hj)) (c.le_D hj hxj)⟩

theorem steps : Windows.steps c.D := by
  constructor
  · refine ⟨(Finset.range (c.n+1)).image c.edge,?_⟩
    intro x _ y _ hxy hcut u hu
    have hz : (1-u)*x+u*y ∈ Icc x y := by
      exact ⟨by linarith only [mul_nonneg hu.1 (sub_nonneg.mpr hxy.le)],
        by linarith only [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hxy.le)]⟩
    simp only [D,ite_true]
    apply iSup_congr
    intro i
    have he (j : ℕ) (hj : j ≤ c.n) := hcut _ (Finset.mem_image.mpr
      ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩)
    have h₁ := he i i.2.le
    have h₂ := he (i+1) i.2
    have hiff : (1-u)*x+u*y ∈ c.band i ↔ x ∈ c.band i := by
      constructor
      · intro hv
        exact ⟨le_of_not_gt fun h => h₁ ⟨h.le,hv.1.trans hz.2⟩,hz.1.trans hv.2⟩
      · intro hv
        exact ⟨hv.1.trans hz.1,le_of_not_gt fun h => h₂ ⟨hv.2,h.le.trans hz.2⟩⟩
    rw [hiff]
  · exact Measurable.iSup fun _ => Measurable.ite measurableSet_Icc
      measurable_const measurable_const

end Cells
end Sharp.Fixed.DirectCheck
