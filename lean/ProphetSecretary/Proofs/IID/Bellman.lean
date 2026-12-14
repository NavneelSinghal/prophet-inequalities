module

public import ProphetSecretary.Proofs.IID.BellmanLegal

/-! The Poisson Bellman equations in iid/preliminaries.tex. Verification
identifies the analytic solution with the true game values even when
the stream marks are unbounded. The threshold may accept ties. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID

namespace Ranked

theorem bellman_eq (I : Ranked) : I.equations I.V I.W := by
  obtain ⟨v,w,h⟩ := I.eqs
  obtain ⟨hv,hw⟩ := VW h
  refine ⟨I.V_at_zero,by simp [W],?_⟩
  intro s hs
  obtain ⟨hd,he⟩ := h.2.2 s hs
  rw [hv hs,hw hs]
  exact ⟨hd.congr (fun _ hx => hv hx) (hv hs),he.congr (fun _ hx => hw hx) (hw hs)⟩

theorem rule_one (I : Ranked) : I.rule I.V I.W 1 true = I.threshold := by
  have he (x : ℝ) : (if x = 0 then I.U 0 else I.W x / x) = I.U x := by
    split
    · subst x; rfl
    · next hn => exact mul_div_cancel_left₀ _ hn
  funext u E e
  simp only [rule,threshold,one_mul,true_and,he]
  split_ifs <;> rfl

theorem phase_one (I : Ranked) : I.phase true 1 = I.game := by
  simp [phase,game,restricted,Game.subset]

theorem W_deriv (I : Ranked) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    HasDerivWithinAt I.W (s * (∫ z, pos (I.x z-I.U s) ∂I.ranks) + max I.d (I.V s))
      (Icc 0 1) s := by
  have he (z : ℝ) : pos (s*I.x z - I.W s) = s * pos (I.x z - I.U s) := by
    rw [W,← mul_sub,pos,pos,mul_max_of_nonneg _ _ hs.1.le,mul_zero]
  have hw := (I.bellman_eq.2.2 s (Ioc_subset_Icc_self hs)).2
  simp_rw [he,integral_const_mul] at hw
  exact hw

end Ranked

/-- iid/preliminaries.tex:148 · lemma lem:poissonbellman -/
theorem bellman_verified (I : Ranked) :
    I.equations I.V I.W ∧
    (∀ v w, I.equations v w → EqOn v I.V (Icc 0 1) ∧ EqOn w I.W (Icc 0 1)) ∧
    (∀ s ∈ Ioc (0:ℝ) 1, HasDerivWithinAt I.W
      (s * (∫ z, pos (I.x z-I.U s) ∂I.ranks) + max I.d (I.V s)) (Icc 0 1) s) ∧
    Tendsto I.U (𝓝[>] 0) (𝓝 I.d) ∧ I.game.V = I.U 1 ∧
    I.game.Legal I.threshold ∧ I.game.value I.threshold = I.game.V ∧
    (∀ v w, v ∈ Ioo 0 I.rate → w ∈ Ioo 0 I.rate → v ≤ w →
      ∀ z, z ≤ I.x w → z ≤ I.x v) := by
  have ht := (Ranked.phase_exact I.bellman_eq (s := 1) ⟨zero_lt_one,le_rfl⟩ true).2
  rw [I.phase_one,I.rule_one] at ht
  refine ⟨I.bellman_eq,fun _ _ h => I.unique h I.bellman_eq,fun _ hs => I.W_deriv hs,
    ?_,congrArg Game.V I.phase_one.symm,ht.1,ht.2,fun _ _ hv hw h _ hz => hz.trans (I.anti hv hw h)⟩
  apply (I.at_zero I.bellman_eq).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact mul_div_cancel_left₀ _ (show 0 < s from hs).ne'

end Sharp.IID
