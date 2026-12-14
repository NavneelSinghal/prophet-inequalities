module

public import ProphetSecretary.FixedOffer
public import ProphetSecretary.Proofs.Trials
public import ProphetSecretary.Proofs.Fixed.NumericalEndpoints
public import ProphetSecretary.Proofs.Fixed.LossPair
public import ProphetSecretary.Proofs.Fixed.LossStream
public import ProphetSecretary.Proofs.Fixed.LogPlan
public import ProphetSecretary.Proofs.Fixed.GainIntegral
public import ProphetSecretary.Proofs.Fixed.Parameters
public import ProphetSecretary.Proofs.Fixed.Regular
public import ProphetSecretary.Proofs.Fixed.Information
public import ProphetSecretary.Proofs.Fixed.PlanMono
public import ProphetSecretary.Proofs.Fixed.CopyValue
public import ProphetSecretary.Proofs.Fixed.RankFinal
import ProphetSecretary.Proofs.Fixed.CertAssembly
import ProphetSecretary.Proofs.Fixed.RaisedComplete
import ProphetSecretary.Proofs.Fixed.DirectComplete

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Fixed

/-- ps/fix.tex:324 · lemma fix:tel -/
theorem copy_value (F : Reduction) (h : F.base) :
    (∀ ν, F.referenceLaw ν →
      let R := restricted F.d ν 1
      F.copy - C*F.E.G.P = R.V - C*R.P - F.lossSum + F.adjustment ν) ∧
    (F.linearPlan → F.copy = F.d + F.G*F.plan.U 1 - F.lossSum + F.refund) := by
  exact Copy.copy_value F h

/-- ps/fix.tex:484 · lemma fix:variance -/
theorem variation_gain (F : Reduction) (h : F.base) (hp : F.standard)
    (hb : F.d < F.E.B F.labels 1) (H : ℝ) (he : ∀ i ∈ F.labels, F.e i ∈ Icc 0 H) :
    0 < F.Lavg H ∧
    F.E.q / (2*F.Lavg H) * (∑' i : F.labels, F.z i * (1-F.z i) * F.Δ i ^ 2) ≤ F.gain ∧
    ∀ i ∈ F.labels, F.E.odds i * (F.e i + F.a/2) ≤ F.Δ i := by
  refine Gain.of_information F h hp hb H he (Gain.information PS.first_offer h hp ?_) (plan_mono h)
  rcases hp with hl | ⟨ν,hν⟩
  · exact (Loss.affine_shape h hl).mono
  · exact plan_mono h ν hν

/-- ps/fix.tex:733 · lemma fix:minloss -/
theorem pair_loss (F : Reduction) (h : F.base) (hp : F.standard) (i : ℕ) (hi : i ∈ F.labels) :
    F.loss i / (F.G * F.E.pᵢ i * F.E.kᵢ i) ≤ F.pairBound i := by
  exact Sharp.Fixed.Loss.pair_loss
    (fun _ hG hν _ S _ => (Game.continuous_price hG hν S).mono Ioc_subset_Icc_self)
    F h hp i hi

/-- ps/fix.tex:785 · lemma fix:logloss -/
theorem log_loss (F : Reduction) (h : F.base) (hp : F.standard)
    (H : ℝ) (hH : H ≤ 1) (hb : F.bounded (F.G*H)) (i : ℕ) (hi : i ∈ F.labels) :
    F.loss i / (F.G * F.E.pᵢ i * F.E.kᵢ i) ≤
      ∫ x, F.plan.L F.l (F.E.kᵢ i) x + F.plan.pair F.l H x ∂F.logDraw i := by
  apply Sharp.Fixed.Loss.log_loss h hp hb hi
  intro ν hν
  refine LogPlan.stream ?_ h hν
  intro G μ B hG hμ hj hb m k hm hk
  have he := ((PS.slots G μ B hμ hG hb 1 ⟨zero_lt_one,le_rfl⟩).1 m k hm hk).2.2
  have hs : G.subset G.active 1 = G := by simp [Game.subset]
  rw [hs] at he
  simpa only [hj,add_zero,PS.Slots.error] using he

/-- ps/fix.tex:926 · lemma fix:cutnum -/
theorem endpoints (l : ℝ) (hl : l ∈ Icc 0.04 0.65) :
    let v := u l 0.9
    let b := log (1+0.723*l)/l
    let H := (0.723-0.277*v)/(1-0.723*success l+0.277*v*success l)
    v < exp l ∧ 0.1 < v*(1+success l*H)-odds l*H-(1+odds l/2)*b := by
  exact Cutoff.verified_endpoints l hl

/-- ps/fix.tex:1079 · lemma fix:params -/
theorem parameters (l a : ℝ) (h : centralRange l a) :
    ∃ z, reference l a z ∧ (a = 0.5 → u l 0.5 < u l 0.565*(1-l*z)) := by
  exact Param.verified_parameters l a h

/-- ps/fix.tex:1233 · lemma fix:centralcheck -/
theorem central_comparison (l a z G : ℝ) (hr : centralRange l a) (hz : reference l a z)
    (hs : scale l a z G) (k : ℝ) (hk : k ∈ Ioc 0 l) :
    ∃ t : Tangent, t.valid l a k ∧ Monotone (t.line l a (cap l a z) G k true) ∧
      ∀ ν p, raised l a z G ν p → ∀ x ∈ Icc (0:ℝ) 1,
        0.000001 ≤ t.line l a (cap l a z) G k true x +
          (∫ y in min x z..z, C₁ l a y)/success k - p.L l k x - p.pair l 1 x := by
  exact Cert.central_comparison Cert.RaisedAssembly.verified l a z G hr hz hs k hk

/-- ps/fix.tex:1328 · proposition prop:direct -/
theorem by_rank (F : Reduction) (h : F.base) (hp : F.linearPlan)
    (hb : F.d < F.E.B F.labels 1) (hd : 0.72*F.E.q ≤ F.d)
    (hc : F.bounded (cap F.l F.a 0)) (hr : F.a ∈ Icc 0.1 0.9)
    (D : Fn) (hD : Windows.steps D) (hn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ D x)
    (ht : ∀ i ∈ F.labels, ∃ t, debit F.l F.a F.G (F.E.kᵢ i) D t) :
    direct F.l F.a D ≤ (F.E.G.V - 0.72263539*F.E.G.P)/F.G := by
  exact Rank.by_rank PS.first_offer F h hp hb hc D hD ht

/-- ps/fix.tex:1391 · lemma fix:directcheck -/
theorem direct_integral (l a G : ℝ) (hr : directRange l a) (hG : G ∈ Icc 1 (1+l*cap l a 0)) :
    ∃ D : Fn, Windows.steps D ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ D x) ∧
      (∀ k ∈ Ioc 0 l, ∃ t, debit l a G k D t) ∧ 0.000001 < direct l a D := by
  exact Cert.Direct.directIntegral l a G hr hG

end Sharp.Fixed
