module

public import ProphetSecretary.Proofs.Fixed.CopyTelescope
public import ProphetSecretary.Proofs.Fixed.LogPlan
public import ProphetSecretary.Proofs.Games.FlowSlots
public import ProphetSecretary.Proofs.Games.FlowComparison
public import ProphetSecretary.Proofs.Games.FlowEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Copy
open Loss
variable {F : Reduction} {φ : Fn} {z t : ℝ}
open PS LogPlan IID.Finite PS.Approximation
variable {ν : Law}

theorem linear_prices (h : F.base) (hp : F.linearPlan) : Prices F (fun x => 1-F.l*x) := by
  have hl : 0 < F.l := lt_of_lt_of_le (by norm_num) h.2.2.2.2.2.2.1.1
  have ha := h.2.2.2.2.2.2.2.1
  constructor
  · fun_prop
  · rw [hp.1]
    exact Linear.U_cont hl ha.1
  · rw [hp.1]
    exact fun s _ => (Linear.v_deriv hl F.a s).continuousAt.continuousWithinAt
  · rw [hp.1,h.2.2.2.2.2.2.2.2.2.1]
    simp only [affine,I,u,zero_sub,neg_mul_neg]
    ring
  · intro s _
    rw [hp.1]
    exact Linear.v_sign hl
  · intro s hs
    rw [hp.1]
    apply ((hasDerivAt_id' s).fun_mul (Linear.U_deriv hl ha.1 hs.1)).congr_deriv
    unfold Linear.slope gap
    have := hs.1
    field_simp
    ring
  · intro s _
    rw [hp.1]
    exact Linear.v_deriv hl _ _

theorem estimate : Universal.Estimate :=
  fun _ _ _ h hν hJ hb =>
    Flow.online (Flow.finite_reverse Flow.first_equation) h hb hν (by rw [hJ,add_zero])

theorem stream_prices (h : F.base) (hν : F.referenceLaw ν) : Prices F (drift F ν) := by
  obtain ⟨A,hA⟩ := hν.2.2.1
  let B := max F.d A
  have hd : F.d ∈ Icc 0 B := ⟨(d_pos h).le,le_max_left _ _⟩
  have hm : positiveMarks ν B := ⟨hν.1,hA.mono fun _ hy =>
    ⟨(d_pos h).trans_le hy.1,hy.2.trans (le_max_right _ _)⟩⟩
  have hi := LogPlan.stream estimate h hν
  have hp := hν.2.2.2.2
  have he : F.d + F.G * F.plan.v 0 = 0 := by
    rw [hp.2.1,mul_div_cancel₀ _ (scale_pos h).ne',add_neg_cancel]
  refine ⟨?_,hi.cont,?_,he,fun s hs => (hp.2.2 s ⟨hs.1,hs.2.le⟩).2.2,hi.pending,hi.used⟩
  · have hd : drift F ν = fun x => (1 + LogPlan.payoff ν (F.d + F.G*x))/F.G := by
      simp only [funext_iff,drift,LogPlan.payoff,sub_add_eq_sub_sub]
      exact fun _ => trivial
    rw [hd]
    exact (continuous_const.add ((payoff_cont hm).comp
      (continuous_const.add (continuous_const.mul continuous_id)))).div_const _
  · refine (((cont hd hm ∅).sub (continuousOn_const (c:=F.d))).div_const F.G).congr ?_
    intro s hs
    have hv : (restricted F.d ν 1).v ∅ s = F.d + F.G * F.plan.v s := by
      rcases hs.1.eq_or_lt with rfl|hs'
      · rw [he]
        exact tendsto_nhds_unique ((approx estimate hd hm).spent 0 ⟨le_rfl,zero_le_one⟩)
          (tendsto_const_nhds.congr' (.of_forall fun _ => by simp [used,index,V]))
      · exact (hp.2.2 s ⟨hs',hs.2⟩).2.1.symm
    simp only [Pi.sub_apply,hv,add_sub_cancel_left,mul_div_cancel_left₀ _ (scale_pos h).ne']

theorem stream_value (hν : F.referenceLaw ν) :
    F.d + F.G * F.plan.U 1 = (restricted F.d ν 1).V := by
  rw [(hν.2.2.2.2.2.2 1 ⟨zero_lt_one,le_rfl⟩).1]
  simp [Game.v,Game.subset,restricted]

end Sharp.Fixed.Copy
