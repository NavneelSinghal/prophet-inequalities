module

public import ProphetSecretary.Proofs.IID.BarrierRead
public import ProphetSecretary.Proofs.IID.BarrierMul
import Mathlib.Tactic.Ring

/-! Raise the candidate polynomials by nonnegative linear corrections.
The residual tests then give supersolutions throughout one step. -/
@[expose] public section
noncomputable section
open Real Set
namespace Sharp.IID.Upper.Barrier
open Ranked.BellmanODE (gain_mono)

private theorem num_mono : Monotone num := fun _ _ h =>
  num_le.mpr h

private theorem read_pair (a b : ℤ) (x : ℝ) :
    readP [a,b] x = num a + num b*x := by
  simp only [readP,val,num]
  ring

private theorem bump_eq (P : Coeffs) (b : ℤ) (x : ℝ) :
    readP (plus P [0,b]) x = readP P x + num b*x := by
  rw [readP_plus,read_pair,num_zero,zero_add]

private theorem bump_le (P : Coeffs) {b : ℤ} (hb : 0 ≤ b) {x : ℝ} (hx : 0 ≤ x) :
    readP P x ≤ readP (plus P [0,b]) x := by
  rw [bump_eq]
  exact le_add_of_nonneg_right (mul_nonneg (num_zero.ge.trans (num_mono hb)) hx)

private theorem bump_deriv (P : Coeffs) (b : ℤ) (x : ℝ) :
    HasDerivAt (readP (plus P [0,b])) (readP (derivative P) x + num b) x := by
  rw [funext (bump_eq P b)]
  have he : HasDerivAt (readP P) (readP (derivative P) x) x := (val_hasDeriv P x).div_const _
  have hx := he.add ((hasDerivAt_id' x).const_mul (num b))
  rw [mul_one] at hx
  exact hx

private theorem residual (P Q : Coeffs) (h : ℤ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    num h * readP Q x ≤ readP (derivative P) x +
      num (top (subP (prod [h] Q) (derivative P))) := by
  have he := top_le (subP (prod [h] Q) (derivative P)) hx
  rw [readP_subP] at he
  have hm := prod_le [h] Q hx
  rw [readP_singleton] at hm
  exact hm.trans (sub_le_iff_le_add'.mp he)

theorem Step.safe (p : Step) (hp : p.ok = true)
    (hg : ∀ (T Y : Coeffs) (c : Cuts), c.ok = true → ∀ x ∈ Icc (0:ℝ) 1,
      0 ≤ readP T x → Ranked.BellmanODE.gain stream (readP T x) (readP Y x) ≤
        readP (gain T Y c) x)
    {v w : ℝ → ℝ} (hl : limiting stream v w)
    (hv : v (num p.a) ≤ num (evalZ p.V 0)) (hw : w (num p.a) ≤ num (evalZ p.W 0)) :
    v (num (p.a+p.h)) ≤ num (evalZ p.v 1) ∧
    w (num (p.a+p.h)) ≤ num (evalZ p.w 1) := by
  simp only [Step.ok,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨ha,hh⟩,hb⟩,hX⟩,hY⟩ := hp
  have ha' := num_zero.ge.trans (num_mono ha)
  have hh' := num_zero.ge.trans (num_mono hh)
  have hb' : num p.a + num p.h ≤ 1 := by rw [← num_add,← num_D]; exact num_mono hb
  simp only [num_eval,Int.cast_zero] at hv hw
  simp only [num_add,num_eval,Int.cast_one]
  refine upper_step (V := readP p.v) (W := readP p.w) hl ha' hh' hb' ?_ ?_ ?_
  · simpa only [Step.v,bump_eq,mul_zero,add_zero] using hv
  · simpa only [Step.w,bump_eq,mul_zero,add_zero] using hw
  intro x hx
  refine ⟨_,_,bump_deriv p.V p.bumpV x,bump_deriv p.W p.bumpW x,?_,?_⟩
  · have hg' := hg oneP p.V p.X hX x hx (by rw [readP_oneP]; exact zero_le_one)
    rw [readP_oneP] at hg'
    have hV : readP p.V x ≤ readP p.v x := bump_le _ (le_max_left _ _) hx.1
    have hr := residual p.V (plus oneP (gain oneP p.V p.X)) p.h hx
    rw [readP_plus,readP_oneP,add_comm 1] at hr
    exact (mul_le_mul_of_nonneg_left (add_le_add
      ((gain_mono stream 1 hV).trans hg') le_rfl) hh').trans
      (hr.trans (add_le_add le_rfl (num_mono (le_max_right _ _))))
  · have ht : readP p.time x = num p.a + num p.h*x := read_pair _ _ _
    have hg' := hg p.time p.W p.Y hY x hx
      ((add_nonneg ha' (mul_nonneg hh' hx.1)).trans_eq ht.symm)
    rw [ht] at hg'
    have hW : readP p.W x ≤ readP p.w x := bump_le _ (le_max_left _ _) hx.1
    have hmax : ∃ m, readP m x = max stream.d (readP p.v x) ∧ p.errW m ≤ p.bumpW := by
      rcases le_total (readP p.v x) stream.d with hd|hd
      · exact ⟨[sure],by rw [readP_singleton,num_sure,max_eq_left hd],
          le_max_of_le_right (le_max_left _ _)⟩
      exact ⟨p.v,(max_eq_right hd).symm,le_max_of_le_right (le_max_right _ _)⟩
    obtain ⟨m,hm,hm'⟩ := hmax
    have hr := residual p.W (plus (plus p.time (gain p.time p.W p.Y)) m) p.h hx
    rw [readP_plus,readP_plus,ht,hm,add_comm (num p.a + num p.h*x),add_assoc] at hr
    exact (mul_le_mul_of_nonneg_left (add_le_add
      ((gain_mono stream _ hW).trans hg') le_rfl) hh').trans
      (hr.trans (add_le_add le_rfl (num_mono hm')))

end Sharp.IID.Upper.Barrier
