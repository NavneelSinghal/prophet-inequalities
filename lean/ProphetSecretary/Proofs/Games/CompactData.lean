module

public import ProphetSecretary.Proofs.Games.CompactSort
public import ProphetSecretary.Proofs.Games.PoolMany
public import ProphetSecretary.Proofs.Games.Rate

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Compact
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

def tail (G : Game) (x : ℝ) (i : ℕ) :=
  if i ∈ G.active then (G.law i).real (Ioi x) else 0

def Bounds (Γ : ℕ → Game) : Prop :=
  (∀ x > (0:ℝ), BddAbove (range fun n => (Γ n).count x)) ∧
  ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ x ∈ Ioo (0:ℝ) δ,
    log (1+limsup (fun n => (Γ n).count x) atTop) ≤ K*(1+log (1/x)^2)

structure Rows (Γ : ℕ → Game) (N : Option ℕ) : Prop where
  regular : ∀ n, Flow.regular (Γ n) 1
  finite : ∀ n, (Γ n).active.Finite
  stream : ∀ n, (Γ n).ν = 0
  size : ∀ k, N = some k → ∀ n, (Γ n).active ⊆ Iio k
  increasing : Monotone fun n => (Γ n).active
  tiny : ∀ x > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ n, tail (Γ n) x i ≤ ε
  prophet : ∀ n, 1 ≤ (Γ n).P
  bound : ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 c) ∧ ∀ n,
    (Γ n).bounded (v n) ∧ (Γ n).V ≤ v n ∧ (Γ n).J ∈ Icc (1-v n) (v n)
  counts : Bounds Γ

structure Limit (Γ : ℕ → Game) (N : Option ℕ) (F : Game) : Prop where
  rows : Rows Γ N
  enlarged : F.Enlarged
  price : F.J ∈ Icc (1-c) c
  bounded : F.bounded c
  rough : F.rough
  size : ∀ k, N = some k → F.underCount k
  active : F.active = ⋃ n, (Γ n).active
  running : Tendsto (fun n => (Γ n).J) atTop (𝓝 F.J)
  converge : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),
    Tendsto (fun n => (Γ n).count x) atTop (𝓝 (F.count x)) ∧
    ∀ i, Tendsto (fun n => tail (Γ n) x i) atTop (𝓝 (tail F x i))

end Sharp.PS.Compact
