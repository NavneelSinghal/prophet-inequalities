module

public import ProphetSecretary.Proofs.IID.MiddleSeries
import Mathlib.Tactic.Ring

/-! Evaluate the Taylor polynomial by Horner's rule. The last coefficient
is bounded on the entire step, so it encloses the Lagrange remainder. -/
@[expose] public section
open Real Set
open scoped ContDiff
namespace Sharp.IID.Middle.Series

def horner (center : Series) (dt : Q) : ℕ → Q → Q
  | 0, q => q
  | j+1, q => horner center dt j ((center j).add (dt.mul q))

def endpoint (n : ℕ) (center whole : Series) (dt : Q) : Q :=
  horner center dt (n+1) (whole (n+1))

private theorem horner_holds {center : Series} {dt q : Q} {d y : ℝ} {m : ℕ}
    {c : ℕ → ℝ} (hd : dt.Holds d) (hc : ∀ i < m, (center i).Holds (c i))
    (hq : q.Holds y) :
    (horner center dt m q).Holds ((∑ i ∈ Finset.range m, c i * d^i) + y * d^m) := by
  induction m generalizing q y with
  | zero => simpa [horner] using hq
  | succ m ih =>
    rw [horner,Finset.sum_range_succ]
    have hm := ih (fun i hi => hc i (Nat.lt_succ_of_lt hi))
      ((hc m (Nat.lt_succ_self m)).add (hd.mul hq))
    convert hm using 1
    ring

private theorem taylor_sum (f : ℝ → ℝ) (I : Set ℝ) (a b : ℝ) (n : ℕ) :
    taylorWithinEval f n I a b =
      ∑ i ∈ Finset.range (n+1), coeff I f i a * (b-a)^i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [taylorWithinEval_succ,Finset.sum_range_succ,ih,smul_eq_mul,coeff,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring

theorem endpoint_holds {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) {n : ℕ} {center whole : Series} {dt : Q}
    (hd : dt.Holds (b-a)) (hc : Holds center (Icc a b) a n f)
    (hw : ∀ t ∈ Icc a b, Holds whole (Icc a b) t (n+1) f) :
    (endpoint n center whole dt).Holds (f b) := by
  have hc' : ContDiffOn ℝ n f (uIcc a b) := by
    rw [uIcc_of_le hab.le]
    exact hf.of_le (by simp)
  have hd' : DifferentiableOn ℝ (iteratedDerivWithin n f (uIcc a b)) (uIoo a b) := by
    rw [uIcc_of_le hab.le,uIoo_of_lt hab]
    have hs : ContDiffOn ℝ (n+1 : ℕ) f (Icc a b) := hf.of_le (by simp)
    exact (hs.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr n.lt_succ_self)
      (uniqueDiffOn_Icc hab)).mono Ioo_subset_Icc_self
  obtain ⟨t,ht,he⟩ := taylor_mean_remainder_lagrange hab.ne hc' hd'
  rw [uIoo_of_lt hab] at ht
  rw [uIcc_of_le hab.le,taylor_sum] at he
  have hm := horner_holds (m := n+1) (center := center) (c := fun i => coeff (Icc a b) f i a)
    hd (fun i hi => hc i (Nat.le_of_lt_succ hi)) (hw t (Ioo_subset_Icc_self ht) (n+1) le_rfl)
  unfold endpoint
  convert hm using 1
  rw [sub_eq_iff_eq_add'.mp he,coeff]
  ring

end Sharp.IID.Middle.Series
