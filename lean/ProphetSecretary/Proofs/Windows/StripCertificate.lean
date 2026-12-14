module

public import ProphetSecretary.Proofs.Windows.StripProfileTest
public import ProphetSecretary.Proofs.Windows.StripBudget
public import ProphetSecretary.Proofs.Windows.StripLogCost
public import ProphetSecretary.Proofs.Windows.StripWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reduction of a row to the scalar mesh inequalities, the two strip
recurrences, and a budget. Both recurrences use the same extremal tables. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Sharp.Windows.Strip
open StripDP WeightsMesh

variable {a : Test} {W χ ω : ℕ → ℝ} {r : Row}

theorem order_between_nodes {f g : Fn} (hf : Affine a f) (hg : Affine a g)
    (hm : 0 < a.m) (h : ∀ i ≤ a.m, f (a.t i) ≤ g (a.t i)) :
    ∀ x ∈ unit, f x ≤ g x := by
  intro x hx
  obtain ⟨i,hi,hu,_⟩ := cell hm hx
  rw [hf.at_node hm hi hu,hg.at_node hm hi hu]
  have hw : (a.t (i+1)-a.t i)*(a.m:ℝ) = 1 := by
    have hp : (0:ℝ) < a.m := Nat.cast_pos.mpr hm
    unfold Test.t
    push_cast
    field_simp
    ring
  have hn := mul_nonneg (sub_nonneg.mpr hu.1) (Nat.cast_nonneg (α:=ℝ) a.m)
  have he := (mul_le_mul_of_nonneg_right (sub_le_sub hu.2 le_rfl)
    (Nat.cast_nonneg (α:=ℝ) a.m)).trans_eq hw
  linarith only [mul_le_mul_of_nonneg_left (h i hi.le) (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_left (h (i+1) hi) hn]

def chargeSlope (a : Test) (j : ℕ) :=
  22 * (a.p.ℓ (LogCost.x (j+1)) - a.p.ℓ (LogCost.x j))

def chargeStart (a : Test) (j : ℕ) :=
  a.p.ℓ (LogCost.x j) - chargeSlope a j * LogCost.x j

theorem charge_eq (hs : Shape a W χ ω) :
    (∫ r in (0:ℝ)..1, -log r*a.p.ℓ r) = ∑ j ∈ Finset.range 22,
      (chargeStart a j * (LogCost.a (LogCost.x (j+1)) - LogCost.a (LogCost.x j)) +
      chargeSlope a j * (LogCost.b (LogCost.x (j+1)) - LogCost.b (LogCost.x j))) := by
  apply LogCost.integral_eq_sum
  intro j hj x hx
  have ht (i : ℕ) : (chargeGrid a).t i = LogCost.x i := by
    norm_num [chargeGrid,Test.t,LogCost.x]
  have he := hs.ell.at_node (show 0 < (chargeGrid a).m by show 0 < 22; decide) hj
    (show x ∈ Icc ((chargeGrid a).t j) ((chargeGrid a).t (j+1)) by simpa only [ht])
  rw [ht,ht,show ((chargeGrid a).m:ℝ) = 22 by norm_num [chargeGrid]] at he
  rw [he]
  unfold chargeStart chargeSlope
  ring

structure Parameters (a : Test) (r : Row) : Prop where
  rate : a.g = reward r.base
  beta : a.β = coeff r.bonus
  left : a.q₀ = val r.lo
  right : a.q₁ = val r.hi
  time : a.m = 4000
  prob : a.n = 1000
  star : a.star ∈ Icc 0 a.q₀
  interval : a.q₀ ∈ Icc 0 a.q₁
  cap : a.q₁ ≤ 1
  knot : ∃ i ≤ a.m, a.star = a.t i
  minimum : a.pmin ∈ Icc 0 (a.β*a.q₀)
  nodes : ∀ i ≤ a.m, a.g ≤ a.p.L (a.t i) ∧ a.p.L (a.t i) ≤ a.p.U (a.t i)
  low : ∀ i < a.m, a.hlow i ∈ Icc 0 (h (a.t i))

theorem Parameters.valid (p : Parameters a r) (s : Shape a W χ ω)
    (c : Checks a W χ ω) : (Kernel.tables a).valid := by
  have hg : a.g ∈ Ioo (0:ℝ) 1 := by
    rw [p.rate]
    unfold reward
    split <;> constructor <;> norm_num
  have hc : Affine a (fun _ => a.g) := by
    intro i hi z hz
    unfold line
    ring
  exact Kernel.valid c.size (by rw [p.prob]; decide) hg (WeightsMesh.valid s c) p.star p.interval
    p.cap p.knot p.minimum (fun x hx =>
      ⟨order_between_nodes hc s.L c.size (fun i hi => (p.nodes i hi).1) x hx,
       order_between_nodes s.L s.U c.size (fun i hi => (p.nodes i hi).2) x hx⟩)
    (fun i hi => ⟨p.low i hi,ω i,fun x hx => s.cost i hi x (Ioo_subset_Ico_self hx)⟩)

theorem certify (p : Parameters a r) (s : Shape a W χ ω) (c : Checks a W χ ω)
    (pr : ProfileTest (Kernel.tables a) r)
    (ho : Controls (Kernel.tables a) false 0) {d : ℝ} (hd : Controls (Kernel.tables a) true d)
    (b : Budget (Kernel.tables a) W χ d) : Evidence r (Kernel.tables a) := by
  have ha := p.valid s c
  have s' : Shape (Kernel.tables a) W χ ω :=
    ⟨s.L,s.U,s.ell,s.weight,s.ratio,s.cost,s.last,s.meas⟩
  obtain ⟨u,hu,hb⟩ := b.sound ha p.time s'.baseMesh (s'.mesh c.size)
  exact ⟨p.rate,p.beta,p.left,p.right,ha,p.time,p.prob,ho,⟨d,u,hd,hu,hb⟩,
    fun A D d q β hs ht hm => pr.sound ha p.rate p.left p.right A D d q β hs ht hm⟩

end Sharp.Windows.Strip
