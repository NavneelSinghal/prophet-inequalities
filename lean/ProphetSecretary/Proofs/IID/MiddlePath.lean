module

public import ProphetSecretary.Proofs.IID.MiddleScheduleAnchor
public import ProphetSecretary.Proofs.IID.MiddleResidual

/-! The two arcs of the rank ODE in physical rank coordinates.
B, K and P on the delayed arc are sampled at the earlier time S(v).
The coordinate Z accumulates the two contributions to the miss probability. -/
@[expose] public section
noncomputable section
open Real Set
namespace Sharp.IID.Middle

structure Path (l c : ℝ) where
  θ : ℝ → ℝ
  S : ℝ → ℝ
  k : ℝ → ℝ
  Z : ℝ → ℝ
  B : ℝ → ℝ
  K : ℝ → ℝ
  P : ℝ → ℝ
  cp : 0 < c
  cl : c < l
  θc : ContinuousOn θ (Icc 0 l)
  Sc : ContinuousOn S (Icc 0 l)
  kc : ContinuousOn k (Icc 0 l)
  Zc : ContinuousOn Z (Icc 0 l)
  Bc : ContinuousOn B (Icc c l)
  Kc : ContinuousOn K (Icc c l)
  Pc : ContinuousOn P (Icc c l)
  θ0 : θ 0 = 0
  k0 : k 0 = 1
  Z0 : Z 0 = 0
  B0 : B c = 0
  K0 : K c = 1
  P0 : P c = 0
  S0 : ∀ v ∈ Icc 0 c, S v = 0
  θmono : StrictMonoOn θ (Icc 0 l)
  Smono : StrictMonoOn S (Icc c l)
  θu : ∀ v ∈ Icc 0 l, θ v < 1
  kp : ∀ v ∈ Icc 0 l, 0 < k v
  sep : S l < θ c
  χu : χ l (θ l) (k l) < 1
  slope : ℝ → ℝ
  off : ∀ v ∈ Ioo 0 c, slope v = 0
  ode : ∀ v ∈ Ioo 0 l, v ≠ c →
    let ω := (lower * exp (-v) - P v * slope v) / (1 - θ v)
    HasDerivAt S (slope v) v ∧ HasDerivAt θ (ω / k v) v ∧ HasDerivAt k (-v * ω) v ∧
    HasDerivAt Z (ω * exp (l*θ v) + (l-v)*exp (l*S v)*P v*slope v) v
  early : ∀ v ∈ Ioo c l,
    HasDerivAt B (slope v*(1-S v)*K v*exp (B v)/lower) v ∧
    HasDerivAt K (-slope v*B v*K v) v ∧
    HasDerivAt P (slope v*(K v-v*P v)) v

namespace Path
variable {l c : ℝ} (p : Path l c)
def H := l * (1-lower-exp (-l)*p.Z l) +
    p.k l*exp (-l*(1-p.θ l))*log (χ l (p.θ l) (p.k l))
def threshold := p.θ l - log (χ l (p.θ l) (p.k l))/l

include p in
theorem lp : 0 < l := p.cp.trans p.cl
theorem θsep : p.S l < p.θ l :=
  p.sep.trans (p.θmono ⟨p.cp.le,p.cl.le⟩ ⟨p.lp.le,le_rfl⟩ p.cl)
theorem threshold_range : p.threshold ∈ Ioo (p.θ l) 1 :=
  threshold_mem p.lp (p.kp l ⟨p.lp.le,le_rfl⟩) p.χu

end Path
end Sharp.IID.Middle
