module

public import ProphetSecretary.Proofs.IID.MiddleShape
public import ProphetSecretary.Proofs.IID.MiddlePath

/-! The two consecutive normalized rank intervals in anchor.py. Each
derivative is taken with respect to the local parameter r from 0 to 1. -/
@[expose] public section
noncomputable section
open Real Set
namespace Sharp.IID.Middle

structure Arcs (l : ℝ) where
  T₁ : ℝ → ℝ
  k₁ : ℝ → ℝ
  Z₁ : ℝ → ℝ
  T₂ : ℝ → ℝ
  k₂ : ℝ → ℝ
  Z₂ : ℝ → ℝ
  B : ℝ → ℝ
  K : ℝ → ℝ
  P : ℝ → ℝ
  cp : 0 < l-δ
  T₀ : T₁ 0 = 0
  k₀ : k₁ 0 = 1
  Z₀ : Z₁ 0 = 0
  Tjoin : T₁ 1 = T₂ 0
  kjoin : k₁ 1 = k₂ 0
  Zjoin : Z₁ 1 = Z₂ 0
  B₀ : B 0 = 0
  K₀ : K 0 = 1
  P₀ : P 0 = 0
  first : ∀ r ∈ Icc (0:ℝ) 1,
    let v := (l-δ)*r
    let ω := (l-δ)*lower*exp (-v)/(1-T₁ r)
    HasDerivWithinAt T₁ (ω/k₁ r) (Icc 0 1) r ∧
    HasDerivWithinAt k₁ (-v*ω) (Icc 0 1) r ∧
    HasDerivWithinAt Z₁ (ω*exp (l*T₁ r)) (Icc 0 1) r
  second : ∀ r ∈ Icc (0:ℝ) 1,
    let v := l-δ+δ*r
    let ω := (δ*lower*exp (-v) - σ' r*P r)/(1-T₂ r)
    HasDerivWithinAt T₂ (ω/k₂ r) (Icc 0 1) r ∧
    HasDerivWithinAt k₂ (-v*ω) (Icc 0 1) r ∧
    HasDerivWithinAt Z₂ (ω*exp (l*T₂ r) + (l-v)*exp (l*σ r)*P r*σ' r) (Icc 0 1) r ∧
    HasDerivWithinAt B (σ' r*(1-σ r)*K r*exp (B r)/lower) (Icc 0 1) r ∧
    HasDerivWithinAt K (-σ' r*B r*K r) (Icc 0 1) r ∧
    HasDerivWithinAt P (σ' r*(K r-v*P r)) (Icc 0 1) r
  first_range : ∀ r ∈ Icc (0:ℝ) 1, T₁ r < 1 ∧ 0 < k₁ r
  second_range : ∀ r ∈ Icc (0:ℝ) 1, T₂ r < 1 ∧ 0 < k₂ r
  speed : ∀ r ∈ Ioo (0:ℝ) 1, 0 < δ*lower*exp (-(l-δ+δ*r)) - σ' r*P r
  sep : τ < T₁ 1
  χu : χ l (T₂ 1) (k₂ 1) < 1

namespace Arcs

variable {l : ℝ} (a : Arcs l)

def H := l * (1-lower-exp (-l)*a.Z₂ 1) +
    a.k₂ 1*exp (-l*(1-a.T₂ 1))*log (χ l (a.T₂ 1) (a.k₂ 1))

end Arcs
end Sharp.IID.Middle
