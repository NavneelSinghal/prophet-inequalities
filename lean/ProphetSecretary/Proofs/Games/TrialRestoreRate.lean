module

public import ProphetSecretary.Proofs.Games.TrialRestoreData
public import ProphetSecretary.Proofs.Games.TrialSurvival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Restore
open Trial Flow
variable {G R F : Game} {σ : ℕ → Law} {B z s : ℝ} {S A : State}

def reward (F : Game) (σ : ℕ → Law) (j : ℕ) := fee F (gain (σ j))

theorem reward_cont (h : Data G R F σ B z) {j : ℕ} (hj : j ∈ F.indices) (S : State) :
    Continuous (reward F σ j S) := by
  have := h.fin _ hj
  exact continuous_fee h.full (gain_cont _ (h.int _ hj)) S

theorem reward_bound (h : Data G R F σ B z) {j : ℕ} (hj : j ∈ F.indices)
    (T : State) (s : ℝ) (hs : s ∈ Icc 0 1) :
    |reward F σ j T s| ≤ ∫ x, |x| ∂σ j := by
  have := h.fin _ hj
  rw [reward,fee_at _ _ _ hs]
  apply gain_bound (h.int _ hj)
  have he := Game.wait_le_V (Game.bounded_subset h.full.1 T hs)
  rw [show (F.subset T s).bonus = 0 from h.full.2.1,add_zero] at he
  exact (mul_nonneg hs.1 h.full.1.2.1).trans he

theorem rate_one (h : Data G R F σ B z) (n : ℕ) {j : ℕ} (hj : j ∈ F.indices)
    (hs : s ∈ Ioo 0 1) (T : State) :
    gain (R.marks j) (continuation R T s) - gain (F.marks j) (continuation F T s) +
        reward F σ j T s + (R.marks j).real univ * diffV R F z n T s ≤
      ∫ x, if x ≤ price R 0 T s then diffV R F z n T s else 0 ∂R.marks j := by
  have ham {H : Game} (hr : regular H B) (ha : F.active = H.active) :
      IsFiniteMeasure (H.marks j) ∧ Integrable id (H.marks j) := by
    cases j with
    | zero => exact ⟨⟨hr.2.2.2.1⟩,stream_integrable hr⟩
    | succ i =>
      have hi : i ∈ H.active := by rw [← ha];simpa [Game.indices] using hj
      have ho := (hr.1.2.2.1 i hi).1
      have := ho.1
      exact ⟨inferInstanceAs (IsFiniteMeasure (H.law i)),ho.2.2⟩
  obtain ⟨_,hr⟩ := ham h.shifted h.same
  obtain ⟨_,hg⟩ := ham h.old h.base
  have hp : 0 < continuation R T s := by
    have hh := regular_subset h.shifted T (Ioo_subset_Ioc_self hs)
    have hv := Game.wait_le_V hh.1
    rw [hh.2.1,add_zero] at hv
    exact hh.2.2.1.trans_le hv
  have hx := vpos h.full T (Ioo_subset_Ioc_self hs)
  rw [reward,fee_at _ _ _ (Ioo_subset_Icc_self hs),h.add j hj _ hx,
    show ∀ x y z : ℝ, x-(y+z)+z = x-y by intros;ring,price_at _ _ _ (Ioo_subset_Icc_self hs)]
  exact gain_tangent hr hg (bonus_mem h.pos n (Ioo_subset_Icc_self hs)) hp hx (h.law j hj)

theorem rate_total (h : Data G R F σ B z) (n : ℕ) (hS : ↑S ⊆ F.active)
    (hs : s ∈ Ioo 0 1) :
    let d := diffV R F z n
    income R S s + cash z n S s - income F S s +
      (R.ν.real univ + S.card/s)*d S s ≤
      rateFees (cash z n - reward F σ 0) (fun i => reward F σ (i+1)) S s +
        (∫ x, if x ≤ price R 0 S s then d S s else 0 ∂R.ν) +
      ∑ i ∈ S, (∫ x, if x ≤ price R 0 (S.erase i) s then d (S.erase i) s else 0 ∂R.law i)/s := by
  intro d
  have h0 := rate_one h n (mem_insert 0 _) hs S
  simp only [Game.marks] at h0
  have hlabel (i : ℕ) (hi : i ∈ S) :=
    rate_one h n (show i+1 ∈ F.indices from Or.inr ⟨i,hS hi,rfl⟩) hs (S.erase i)
  have hl (i : ℕ) (hi : i ∈ S) :
      (gain (R.law i) (continuation R (S.erase i) s) + continuation R (S.erase i) s -
        continuation R S s)/s -
      (gain (F.law i) (continuation F (S.erase i) s) + continuation F (S.erase i) s -
        continuation F S s)/s +
      reward F σ (i+1) (S.erase i) s/s + d S s/s ≤
      (∫ x, if x ≤ price R 0 (S.erase i) s then d (S.erase i) s else 0 ∂R.law i)/s := by
    have hr : i ∈ R.active := by rw [← h.same]; exact hS hi
    have := (h.shifted.1.2.2.1 i hr).1.1
    have hw := hlabel i hi
    simp only [Game.marks,probReal_univ,one_mul] at hw
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hw hs.1.le)
    unfold d diffV
    ring
  have hsum := Finset.sum_le_sum hl
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hsum
  rw [income,income,h.rate,rateFees,Pi.sub_apply,Pi.sub_apply]
  dsimp only [d] at *
  linarith only [h0,hsum,show (S.card:ℝ) / s * diffV R F z n S s =
    S.card * (diffV R F z n S s / s) by ring]

end Sharp.PS.Restore
