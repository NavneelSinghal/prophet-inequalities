module

public import ProphetSecretary.Proofs.IID.MiddlePath
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Recover the earlier pending cutoff and survival along the delayed arc.
The pending survival identity uses only the rank equations for θ and k,
before identifying P with the probability of rejection. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology

namespace Sharp.IID.Middle.Path

variable {l c : ℝ} (p : Path l c) {r : Admission.Rule}

/-- The two logarithmic derivatives cancel on both open arcs. -/
theorem pending_survival (hb : Continuous r.b) (inv : ∀ v ∈ Icc 0 l, r.b (p.θ v) = v)
    {z : ℝ} (hz : z ∈ Icc 0 l) : r.Φ (p.θ z) = p.k z := by
  let F := fun t => ∫ x in (0:ℝ)..t, r.b x
  have hf : Continuous F :=
    intervalIntegral.continuous_primitive (fun _ _ => hb.intervalIntegrable _ _) _
  have hg : ContinuousOn (fun x => F (p.θ x) + log (p.k x)) (Icc 0 l) :=
    (hf.comp_continuousOn p.θc).add (p.kc.log (fun x hx => (p.kp x hx).ne'))
  have hd (x) (hx : x ∈ Ioo 0 l) (hne : x ≠ c) :
      HasDerivAt (fun y => F (p.θ y) + log (p.k y)) 0 x := by
    obtain ⟨_,ht,hk,_⟩ := p.ode x hx hne
    have dF : HasDerivAt F (r.b (p.θ x)) (p.θ x) :=
      intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
        hb.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt
    rw [inv x (Ioo_subset_Icc_self hx)] at dF
    exact ((dF.comp x ht).add (hk.log (p.kp x (Ioo_subset_Icc_self hx)).ne')).congr_deriv
      (by ring)
  have he := eq_on_pieces hg hd hz
  change F (p.θ z) + log (p.k z) = F (p.θ 0) + log (p.k 0) at he
  rw [p.θ0,p.k0,show F 0 = 0 by simp [F],log_one,add_zero] at he
  change exp (-F (p.θ z)) = _
  rw [show -F (p.θ z) = log (p.k z) by linarith only [he], exp_log (p.kp z hz)]

private lemma early_rank (inv : ∀ v ∈ Icc 0 l, r.b (p.θ v) = v)
    {t : ℝ} (ht : t ∈ Ioo 0 (p.θ c)) :
    r.b t ∈ Ioo 0 c ∧ p.θ (r.b t) = t := by
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc p.cp.le
    (p.θc.mono (Icc_subset_Icc_right p.cl.le))
    (show t ∈ Icc (p.θ 0) (p.θ c) by rw [p.θ0]; exact Ioo_subset_Icc_self ht)
  have hb : r.b t = z := by
    rw [← he, inv z ⟨hz.1,hz.2.trans p.cl.le⟩]
  rw [hb]
  refine ⟨⟨lt_of_le_of_ne hz.1 ?_,lt_of_le_of_ne hz.2 ?_⟩,he⟩
  · intro h
    exact ht.1.ne (p.θ0.symm.trans ((congrArg p.θ h).trans he))
  · intro h
    exact ht.2.ne (he.symm.trans (congrArg p.θ h))

theorem inverse_ode (hb : Continuous r.b) (inv : ∀ v ∈ Icc 0 l, r.b (p.θ v) = v)
    (v : ℝ) (hv : v ∈ Ioo c l) :
    HasDerivAt (fun t => r.b (p.S t))
      (p.slope v*(1-p.S v)*r.Φ (p.S v)*exp (r.b (p.S v))/lower) v ∧
    HasDerivAt (fun t => r.Φ (p.S t)) (-p.slope v*r.b (p.S v)*r.Φ (p.S v)) v := by
  have hs : p.S v ∈ Ioo 0 (p.θ c) := by
    have hm := p.Smono
    have hv' := Ioo_subset_Icc_self hv
    refine ⟨?_, (hm hv' (right_mem_Icc.mpr p.cl.le) hv.2).trans p.sep⟩
    exact (p.S0 c (right_mem_Icc.mpr p.cp.le)).symm.trans_lt
      (hm (left_mem_Icc.mpr p.cl.le) hv' hv.1)
  have hdS := (p.ode v ⟨p.cp.trans hv.1,hv.2⟩ hv.1.ne').1
  constructor
  · obtain ⟨hz,he⟩ := p.early_rank inv hs
    have hzl : r.b (p.S v) ∈ Ioo 0 l := ⟨hz.1,hz.2.trans p.cl⟩
    have ht := (p.ode _ hzl hz.2.ne).2.1
    rw [p.off _ hz,mul_zero,sub_zero,he] at ht
    have hp := p.pending_survival hb inv (Ioo_subset_Icc_self hzl)
    rw [he] at hp
    have hg : 0 < lower := by norm_num [lower]
    have hn := sub_pos.mpr (hs.2.trans (p.θu c ⟨p.cp.le,p.cl.le⟩))
    have hk := p.kp _ (Ioo_subset_Icc_self hzl)
    have hlocal : ∀ᶠ t in 𝓝 (p.S v), p.θ (r.b t) = t := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t h
      exact (p.early_rank inv h).2
    have db := HasDerivAt.of_local_left_inverse hb.continuousAt ht
      (div_pos (div_pos (mul_pos hg (exp_pos _)) hn) hk).ne' hlocal
    refine (db.comp v hdS).congr_deriv ?_
    rw [hp,exp_neg]
    field_simp
  · have dF : HasDerivAt (fun t => ∫ x in (0:ℝ)..t, r.b x) (r.b (p.S v)) (p.S v) :=
      intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable _ _)
        hb.stronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt
    refine (dF.neg.exp.comp v hdS).congr_deriv ?_
    simp only [Pi.neg_apply,Admission.Rule.Φ]
    ring

end Sharp.IID.Middle.Path
