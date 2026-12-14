module

public import ProphetSecretary.Proofs.Fixed.DirectRowBracket
public import ProphetSecretary.Proofs.Fixed.DirectRowScore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The raised check uses the affine prices at the upper and lower
corners. The upper prices at the extended durations still lie below
the left endpoint of the cell by the same slope estimate as in the
raised plan. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.CheckMoment
open Loss DirectCheck RaisedCheck
variable {d : Band} {m : Cell} {r b k z : ℝ}

private theorem affine_data {l a : ℝ} (hl : 0 < l) (hu : l < 1)
    (ha : a ∈ Ioo (0:ℝ) 1) (z : ℝ) :
    RaisedCheck.Data l a z (affine l a) (fun x => 1-l*x) := by
  have hp := Linear.bellman hl hu ha
  refine ⟨⟨hp.cont,fun s _ => (Linear.v_deriv hl a s).continuousAt.continuousWithinAt,
    hp.mono,hp.spent,hp.order,?_,hp.used⟩,hl,hu,ha,rfl,hp.zero,rfl,hp.anti,
    fun _ => le_rfl,fun _ _ => rfl⟩
  intro t ht
  apply ((hasDerivAt_id' t).fun_mul (hp.pending t ht)).congr_deriv
  unfold Loss.gap
  have := ht.1
  field_simp
  ring

private theorem threshold {f : Fn} {x s : ℝ} (hf : MonotoneOn f unit)
    (hc : ContinuousOn f unit) (h₀ : f 0 ≤ x) (hs : s ∈ unit)
    (hl : s ≤ RaisedCheck.length f x) : f s ≤ x := by
  rcases hs.1.eq_or_lt with h|h
  · exact h ▸ h₀
  have hu : Ioo (0:ℝ) s ⊆ unit := Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2)
  apply ContinuousWithinAt.closure_le (s := Ioo 0 s) (hf := (hc s hs).mono hu)
    (hg := continuousWithinAt_const)
  · rw [closure_Ioo h.ne]
    exact ⟨h.le,le_rfl⟩
  intro t ht
  exact le_of_not_gt fun h' => ht.2.not_ge (hl.trans (cut_lo hf (hu ht) h'.le))

theorem top_valid (hr : r ∈ Icc d.l d.L) (hb : b ∈ Icc d.a d.A)
    (hm : m.Valid d.l d.a z) : d.Valid m := by
  have hl := d.low
  have hu : d.l < 1 := by linarith only [hr.1,hr.2,d.high]
  have ha : d.a ∈ Ioo (0:ℝ) 1 := ⟨d.left,(hb.1.trans hb.2).trans_lt d.right⟩
  have hp := affine_data hl hu ha z
  have h₀ := hm.qmem.1.trans (le_min_iff.mp hm.qmem.2).1
  obtain ⟨hr',hh',_⟩ := hp.lengths m hm le_rfl
  have hv := (Linear.v_sign (s:=0) (a:=d.a) hl).mpr ha.1.le
  exact ⟨hm.rmem,hm.hmem,threshold hp.mono hp.cont (hp.zero.trans_le h₀) hm.rmem hr',
    threshold hp.spent hp.spent_cont (hv.trans h₀) ⟨hm.rmem.1.trans hm.hmem.1,hm.hmem.2⟩ hh'⟩


private theorem longer {f g : Fn} (hf : MonotoneOn f unit) (hg : MonotoneOn g unit)
    (hle : ∀ t ∈ unit, g t ≤ f t) (x : ℝ) :
    RaisedCheck.length f x ≤ RaisedCheck.length g x :=
  intervalIntegral.integral_mono_on zero_le_one
    (cut_int hf x ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one)
    (cut_int hg x ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_le_one)
    (fun s hs => ind_le (fun h => (hle s hs).trans_lt h))

/-- Lower duration tests at the upper prices work throughout the box. -/
theorem valid_transfer (hr : r ∈ Icc d.l d.L) (hb : b ∈ Icc d.a d.A)
    (hm : m.Valid d.l d.a z) : m.Valid r b z := by
  have ht := Linear.bellman d.low (show d.l < 1 by linarith only [hr.1,hr.2,d.high])
    (show d.a ∈ Ioo (0:ℝ) 1 from ⟨d.left,(hb.1.trans hb.2).trans_lt d.right⟩)
  have hp := Linear.bellman (d.rate_mem hr).1 (show r < 1 by linarith only [hr.2,d.high])
    (d.alpha_mem hb)
  have hu := longer ht.mono hp.mono (fun _ hs => (Band.top hr hb hs).1) m.q
  have hv := longer ht.spent hp.spent (fun _ hs => (Band.top hr hb hs).2) m.q
  exact ⟨hm.qmem,hm.rmem,hm.hmem,hm.pending.trans (add_le_add hu le_rfl),
    hm.spent.trans (max_le_max le_rfl (add_le_add hv le_rfl))⟩


/-- The factor on the profile covers the pair correction. In
particular, the conditional extra term in raised.cpp belongs inside
the parentheses multiplying the factor. -/
theorem debit_le_of_raw {j : Band.Bracket} (hr : r ∈ Icc d.l d.L)
    (hb : b ∈ Icc d.a d.A) (hk : k ∈ Ioc 0 r)
    (hs : d.raw m r k ≤ d.score m j r k) :
    RaisedCheck.debit m r b k ≤ (1/2+k/12) *
      (d.prof m j + if 1/2 ≤ m.r then 0 else d.L/120) -
      d.neg m + (1-exp (k-r))*d.late m := by
  have he := (Band.envelope_le hr hb hk m).trans hs
  unfold RaisedCheck.debit
  unfold Band.score at he
  split_ifs
  · simpa only [add_zero] using he
  have hθ : 0 ≤ 1/2+k/12 := by linarith only [hk.1]
  linarith only [he,mul_le_mul_of_nonneg_left hr.2 hθ]

end Sharp.Fixed.CheckMoment
