module

public import ProphetSecretary.Proofs.Games.TrialInfinite

/-! Uniform control of the continuation values under a change of one source. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.Trial
open Flow

private theorem V_change (b : FiniteBound) {G F : Game} {j : ℕ} {μ ν : Law}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ} (h : G.Enlarged) (hf : F.Enlarged)
    (hJ : 0 < G.J) (hm : Integrable id μ) (hn : Integrable id ν) (hj : j ∈ G.indices)
    (hs : Shift G F j μ ν ε) (he : 0 ≤ ε) : |F.V - G.V| ≤ ε * budget μ ν := by
  obtain ⟨hl,hu⟩ := infinite_bound b h hf hJ hm hn hj hs he
  obtain ⟨B,hG⟩ := h.1
  obtain ⟨C,hF⟩ := hf.1
  have hp (R : Game) := abs_le.mp (abs_pay_le (R := R) hG hF hf.2.1 j (charge_bound hm hn he))
  exact abs_le.mpr ⟨(hp G).1.trans hl,hu.trans (hp F).2⟩

private theorem enlarged_subset {G : Game} (h : G.Enlarged) (S : Set ℕ)
    {s : ℝ} (ht : s ∈ Ioc (0:ℝ) 1) : (G.subset S s).Enlarged := by
  obtain ⟨B,hG⟩ := h.1
  exact ⟨⟨B,Game.bounded_subset hG S (Ioc_subset_Icc_self ht)⟩,h.2.1,
    by simp [Game.subset,h.2.2]⟩

/-- A stream perturbation has size sε in a game with remaining horizon s.
A label perturbation retains its size when the label is pending and has
no effect otherwise. Continuity extends the estimate to horizon zero. -/
theorem v_change (b : FiniteBound) {G F : Game} {j : ℕ} {μ ν : Law}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ} (h : G.Enlarged) (hf : F.Enlarged)
    (hJ : 0 < G.J) (hm : Integrable id μ) (hn : Integrable id ν) (hj : j ∈ G.indices)
    (hs : Shift G F j μ ν ε) (he : 0 ≤ ε) (S : Set ℕ) (hS : S ⊆ G.active)
    (s : ℝ) (hst : s ∈ Icc 0 1) : |F.v S s - G.v S s| ≤ ε * budget μ ν := by
  obtain ⟨B,hG⟩ := h.1
  obtain ⟨C,hF⟩ := hf.1
  rw [← closure_Ioc zero_ne_one] at hst
  refine le_on_closure (f := fun t => |F.v S t - G.v S t|) (g := fun _ => ε * budget μ ν)
    ?_ ?_ continuousOn_const hst
  · intro t ht
    have hg := enlarged_subset h S ht
    have hft := enlarged_subset hf S ht
    have hjt : 0 < (G.subset S t).J := mul_pos ht.1 hJ
    have ha : (F.subset S t).active = (G.subset S t).active := by simp [Game.subset,hs.active]
    have hr : (F.subset S t).J = (G.subset S t).J := by simp [Game.subset,hs.running]
    have hb : 0 ≤ budget μ ν := add_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => abs_nonneg _)
    rcases hj with rfl | ⟨i,_,rfl⟩
    · have hshift : Shift (G.subset S t) (F.subset S t) 0 μ ν (t*ε) := by
        refine ⟨ha,hr,hs.labels,fun hne => (hne rfl).elim,?_⟩
        have hmark := congrArg (fun ρ : Law => ENNReal.ofReal t • ρ) hs.marks
        simpa only [Game.marks,Game.subset,smul_add,smul_smul,ENNReal.ofReal_mul ht.1.le]
          using hmark
      exact (V_change b hg hft hjt hm hn (Or.inl rfl) hshift (mul_nonneg ht.1.le he)).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left he ht.2) hb)
    · have hv : (F.subset S t).ν = (G.subset S t).ν := by
        simp [Game.subset,hs.stream (Nat.succ_ne_zero i)]
      by_cases hi : i ∈ S
      · have hshift : Shift (G.subset S t) (F.subset S t) (i+1) μ ν ε :=
          ⟨ha,hr,hs.labels,fun _ => hv,hs.marks⟩
        exact V_change b hg hft hjt hm hn (Or.inr ⟨i,⟨hS hi,hi⟩,rfl⟩) hshift he
      · have heq : F.v S t = G.v S t := by
          refine equivalent_V ha hr (hft.2.1.trans hg.2.1.symm) hv fun k hk => hs.labels k ?_
          exact fun hki => hi (Nat.succ.inj hki ▸ hk.2)
        rw [heq,sub_self,abs_zero]
        exact mul_nonneg he hb
  · rw [closure_Ioc zero_ne_one]
    exact ((Cut.continuous_v hF hf.2.1 S).sub (Cut.continuous_v hG h.2.1 S)).abs

end Sharp.PS.Trial
