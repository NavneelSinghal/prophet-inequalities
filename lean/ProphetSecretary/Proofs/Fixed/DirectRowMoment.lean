module

public import ProphetSecretary.Proofs.Fixed.DirectRowCost
public import ProphetSecretary.Proofs.Fixed.DirectRowProf
public import ProphetSecretary.Proofs.Fixed.DirectRowBracket
public import ProphetSecretary.Proofs.Fixed.CheckMomentDebit
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss
variable {l L a A r b k x y q G s : ℝ} {f g : Fn} {c : Cells}

namespace Band
open RaisedCheck
variable {d : Band} {m : Cell} {j : Bracket}


/-! Replace the three integrals by scalar moment evaluations. The same
bounds apply in the direct and the raised comparisons. -/

theorem raw_le (hr : r ∈ Icc d.l d.L) (hb : b ∈ Icc d.a d.A) (hk : k ∈ Ioc 0 r)
    (hm : d.Valid m) (hj : j.Valid d.L d.A m.hi) (hxy : m.lo ≤ m.hi) :
    d.raw m r k ≤ d.score m j r k := by
  have hh : m.h ∈ unit := ⟨hm.pending.1.trans hm.spent.1,hm.spent.2⟩
  have hL : 0 < d.L := (d.rate_mem hr).1.trans_le hr.2
  have hl : d.l < 1 := by linarith only [hr.1,hr.2,d.high]
  have hu : d.L < 1 := d.high.trans_lt (by norm_num)
  have ha : d.a ∈ Ioo (0:ℝ) 1 := ⟨d.left,(hb.1.trans hb.2).trans_lt d.right⟩
  have hA : d.A ∈ Ioo (0:ℝ) 1 := ⟨(d.alpha_mem hb).1.trans_le hb.2,d.right⟩
  have hθ : 0 ≤ 1/2+k/12 := by linarith only [hk.1]
  have hε := sub_nonneg.mpr (exp_le_one_iff.mpr (sub_nonpos.mpr hk.2))
  refine add_le_add (sub_le_sub
    (mul_le_mul_of_nonneg_left (profile_le hr hb m hj) hθ) ?_)
    (mul_le_mul_of_nonneg_left ?_ hε)
  · have he := cost_eq d.low hl ha (Ioo_subset_Icc_self hA) hm.pending hm.spent
      le_rfl hm.U hm.v
    rw [sub_zero,show pos m.r = m.r from max_eq_left hm.pending.1] at he
    unfold neg
    refine max_le he.ge (integral_nonneg (fun _ => ?_))
    exact mul_nonneg (ind_mem _).1 (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  · have he (s) (hs : s ∈ unit) :=
      prices d.low d.high d.left d.right (hr.1.trans hr.2) (hb.1.trans hb.2) hs
    refine (cost_eq hL hu hA (Ioo_subset_Icc_self ha) hm.pending hm.spent
      (by norm_num : (0:ℝ) ≤ 1/2) ((he _ hm.pending).1.trans (hm.U.trans hxy))
      ((he _ hh).2.trans (hm.v.trans hxy))).trans_le (le_max_left _ _)

theorem raised_debit_le {z : ℝ} (hr : r ∈ Icc d.l d.L) (hb : b ∈ Icc d.a d.A)
    (hk : k ∈ Ioc 0 r) (hm : m.Valid d.l d.a z) (hj : j.Valid d.L d.A m.hi)
    (hxy : m.lo ≤ m.hi) :
    RaisedCheck.debit m r b k ≤ (1/2+k/12) *
      (d.prof m j + if 1/2 ≤ m.r then 0 else d.L/120) -
      d.neg m + (1-exp (k-r))*d.late m :=
  CheckMoment.debit_le_of_raw hr hb hk (raw_le hr hb hk (CheckMoment.top_valid hr hb hm) hj hxy)

end Band
end Sharp.Fixed.DirectCheck
