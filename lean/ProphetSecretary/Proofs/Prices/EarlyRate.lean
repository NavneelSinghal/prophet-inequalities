module

public import ProphetSecretary.Proofs.Prices.EarlyMark
public import ProphetSecretary.Proofs.Prices.EarlyCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The comparison at an ordinary observation, ran.tex 1035–1067.
We condition on the next arrival by the trial equations. The remaining
probability of a pending distinguished clock contributes the factor s.
The benchmark waits s/2 in expectation, so its scaled value is s(b+s/2).
Subtract the total cost of counting every eligible ordinary observation.
The same calculation with p=1, q=0 keeps only the probability of stopping. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Early
open Game PS PS.Flow
variable {G : Game} {B b s p q : ℝ} {S : State} {f : ℝ → ℝ → ℝ}

def proposal (μ : Law) (b p q v : ℝ) := p + q*(b - (gain μ v + v))

def driftCost (G : Game) (f : ℝ → ℝ → ℝ) (S : State) (s : ℝ) :=
  s*(∫ y, f s y ∂G.ν) + ∑ i ∈ S, ((∫ y, f s y ∂G.law i) -
    (count G f S s - count G f (S.erase i) s)/s)

def debt (G : Game) (f : ℝ → ℝ → ℝ) (b p q : ℝ) : Trial.Field :=
  fun S s => if (S : Set ℕ) ⊆ G.active then
    s*miss b p q s - s*q*continuation G (Trial.plus 1 S) s - count G f S s else 0

def changeDebt (G : Game) (f : ℝ → ℝ → ℝ) (b p q : ℝ) (S : State) (s : ℝ) :=
  p + q*(b+s) - q*Trial.adjusted G 1 S s - driftCost G f S s

theorem debt_deriv (hg : regular G B) (hf : Smooth f) (hi : 0 ∈ G.active)
    (hS : (S : Set ℕ) ⊆ (G.without 1).active) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (debt G f b p q S) (changeDebt G f b p q S s) s := by
  have hh : (S : Set ℕ) ⊆ G.active := fun _ h => (hS h).1
  have hd := Trial.adjusted_deriv hg (show 1 ∈ G.indices from Or.inr ⟨0,hi,rfl⟩) hS hs
  have ht := hasDerivAt_id' s
  have hm : HasDerivAt (fun t => t * miss b p q t) (p + q*(b+s)) s := by
    refine (ht.fun_mul ((((ht.div_const 2).const_add b).const_mul q).const_add p)).congr_deriv ?_
    ring
  refine ((hm.fun_sub (hd.const_mul q)).fun_sub (count_deriv hg hf hh hs)).congr_of_eventuallyEq ?_
  exact .of_forall fun t => by simp only [debt,ite_eq_left hh,Trial.scale]; ring

theorem debt_cont (hg : regular G B) (hf : Smooth f) (b p q : ℝ) (S : State) :
    ContinuousOn (debt G f b p q S) (Icc 0 1) := by
  unfold debt
  by_cases hh : (S : Set ℕ) ⊆ G.active
  · simp only [ite_eq_left hh]
    refine ContinuousOn.sub (ContinuousOn.sub ?_ (ContinuousOn.mul ?_
      (Cut.continuous_v hg.1 hg.2.1 (Trial.plus 1 S)))) (count_cont hg hf hh)
    · unfold miss; fun_prop
    · fun_prop
  · simp only [ite_eq_right hh]
    exact continuousOn_const

theorem debt_rate (hg : regular G B) (hJ : G.J = 1) (hi : 0 ∈ G.active)
    (hf : Smooth f) (hl : Covers f b (∫ y, y ∂G.law 0) p q)
    (hS : (S : Set ℕ) ⊆ (G.without 1).active) (hs : s ∈ Ioo (0:ℝ) 1) :
    let d := debt G f b p q
    let r := Trial.price G 1
    changeDebt G f b p q S s + (G.ν.real univ + S.card/s)*d S s ≤
      Trial.fee G (proposal (G.law 0) b p q) S s +
      (∫ x, if x ≤ r S s then d S s else 0 ∂G.ν) +
      ∑ i ∈ S, (∫ x, if x ≤ r (S.erase i) s then d (S.erase i) s else 0 ∂G.law i)/s := by
  intro d r
  have ht := Ioo_subset_Icc_self hs
  have hh : (S : Set ℕ) ⊆ G.active := fun _ h => (hS h).1
  have hi' : 1 ∈ G.indices := Or.inr ⟨0,hi,rfl⟩
  have he := Trial.adjusted_eq hg hg (Trial.unchanged G 1) hi' hS (Ioo_subset_Ioc_self hs)
  have he' := congrArg (q * ·) he
  have : IsFiniteMeasure G.ν := ⟨hg.2.2.2.1⟩
  have hm (T : State) (hT : (T : Set ℕ) ⊆ G.active) (μ : Law) [IsFiniteMeasure μ]
      (hint : Integrable id μ) (hn : ∀ᵐ y ∂μ, 0 ≤ y) :
      μ.real univ * (s * miss b p q s - count G f T s) -
        s*q*Trial.totalGain μ (continuation G (Trial.plus 1 T) s) -
        s*(∫ y, f s y ∂μ) ≤ ∫ x, if x ≤ r T s then d T s else 0 ∂μ := by
    simp only [r,d,Trial.price_at _ _ _ ht,debt,ite_eq_left hT]
    exact mark hint hn hf hl ht (price_ge hg.1 hg.2.1 hJ hi T ht) (count_nonneg hg hf hT ht)
  have hν := hm S hh G.ν (stream_integrable hg) (hg.2.2.2.2.mono fun _ hy => hy.1.le)
  have hw (i : ℕ) (h : i ∈ S) :
      (s * miss b p q s - count G f (S.erase i) s)/s -
        s*q*(Trial.totalGain (G.law i) (continuation G (Trial.plus 1 (S.erase i)) s)/s) -
        (∫ y, f s y ∂G.law i) ≤
        (∫ x, if x ≤ r (S.erase i) s then d (S.erase i) s else 0 ∂G.law i)/s := by
    have ho := (hg.1.2.2.1 i (hh h)).1
    have := ho.1
    have hi := div_le_div_of_nonneg_right
      (hm (S.erase i) (fun _ hx => hh (Finset.erase_subset _ _ hx)) _ ho.2.2 ho.2.1) hs.1.le
    rwa [probReal_univ,one_mul,sub_div,sub_div,mul_div_assoc (s*q),
      mul_div_cancel_left₀ _ hs.1.ne'] at hi
  refine le_trans ?_ (add_le_add (add_le_add le_rfl hν) (Finset.sum_le_sum hw))
  simp only [Trial.scale,Trial.fee_at _ _ _ ht,Trial.base,Game.marks,Nat.succ_ne_zero,
    ite_false,hJ] at he'
  simp only [d,debt,ite_eq_left hh,Trial.fee_at _ _ _ ht,proposal,changeDebt,driftCost,
    sub_div,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  have hc : (S.card:ℝ)/s * (s*miss b p q s - count G f S s) =
      S.card*(s*miss b p q s/s) - S.card*(count G f S s/s) := by ring
  linarith only [he',hc]

end Sharp.Prices.Early
