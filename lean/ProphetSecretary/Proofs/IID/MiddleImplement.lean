module

public import ProphetSecretary.Proofs.IID.MiddleUnique
public import ProphetSecretary.Proofs.IID.MiddleEarlier
public import ProphetSecretary.Proofs.IID.MiddleRejected
public import ProphetSecretary.Proofs.IID.MiddleIntegral
public import ProphetSecretary.Proofs.IID.MiddleCut
public import ProphetSecretary.Proofs.IID.SharedChecks.All

/-! A path of the two rank equations yields a genuine feasible rule. The
auxiliary evolution before the threshold agrees with the actual rule by
uniqueness, which justifies using its values in both terminal integrals. -/
@[expose] public section
noncomputable section
open Real Set
namespace Sharp.IID.Middle

theorem Path.implements {l c : ℝ} (p : Path l c) : Implements l p.H := by
  have ht := p.threshold_range
  have hu := p.θu l ⟨p.lp.le,le_rfl⟩
  have hl : 0 < p.θ l := p.θ0.symm.trans_lt
    (p.θmono ⟨le_rfl,p.lp.le⟩ ⟨p.lp.le,le_rfl⟩ p.lp)
  obtain ⟨r,hr,hT,hb,ha,hh,hi,hj,hb',ha'⟩ := cut_exists p.cp p.cl p.θc p.θmono
    p.θ0 hu.le p.Sc p.S0 p.Smono (p.θsep.trans hu).le ⟨(hl.trans ht.1).le,ht.2.le⟩
  apply p.implements_of_P hr hT hb ha hh hi hj hb' ha'
  apply p.P_eq ha hb hh hj
  have hsc : ContinuousOn p.S (Icc c l) := p.Sc.mono (Icc_subset_Icc_left p.cp.le)
  have hc : Continuous r.Φ :=
    Real.continuous_exp.comp (intervalIntegral.continuous_primitive
      (μ := MeasureTheory.volume) (fun _ _ => hb.intervalIntegrable _ _) 0).neg
  have hs := p.S0 c ⟨p.cp.le,le_rfl⟩
  have hi₀ := hi 0 ⟨le_rfl,p.lp.le⟩
  rw [p.θ0] at hi₀
  exact p.early_unique (hb.comp_continuousOn hsc) (hc.comp_continuousOn hsc)
    (by simpa only [Function.comp_apply,hs] using hi₀)
    (by simp [hs,Admission.Rule.Φ]) (p.inverse_ode hb hi)

theorem both {H : ℝ → ℝ} (h : Bounds H)
    (hs : ∀ l ∈ Icc (0.30:ℝ) 0.55, ∃ c, ∃ p : Path l c, p.H = H l)
    (hCP : CP = infRates univ) (hu : CP < upper) :
    (∀ I : Ranked, lower ≤ I.ratio ∧
      (I.rate ≤ 0.30 ∨ 0.55 ≤ I.rate → 0.722635390 ≤ I.ratio)) ∧
    infRates univ = infRates {l | |l-anchorRate| < 1/10^13} ∧
    infRates univ = infRates (Iic 0.410) := by
  have hp (l : ℝ) (hl : l ∈ Icc (0.30:ℝ) 0.55) : Implements l (H l) := by
    obtain ⟨c,p,he⟩ := hs l hl
    exact he ▸ p.implements
  exact ⟨all_rates h hp Common.FP.exterior_verified,
    localize h hp Common.FP.exterior_verified hCP hu⟩

end Sharp.IID.Middle
