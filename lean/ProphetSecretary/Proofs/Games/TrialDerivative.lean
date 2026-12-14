module

public import ProphetSecretary.Proofs.Games.TrialFinite
public import ProphetSecretary.Proofs.Games.TrialApply
public import ProphetSecretary.Proofs.Games.TrialContinuity

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow Next
variable {G : Game} {B K s : ℝ} {S : State} {p f : Field}

variable {μ ν : Law} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {j : ℕ}

omit [IsFiniteMeasure μ] in
theorem gain_bound (hm : Integrable id μ) (x : ℝ) (hx : 0 ≤ x) :
    |gain μ x| ≤ ∫ y, |y| ∂μ := by
  have he := charge_bound hm (show Integrable id (0 : Law) from integrable_zero_measure)
    zero_le_one x hx
  simpa [charge,delta,budget,gain] using he

theorem delta_pay (h : G.bounded B) (hb : G.bonus = 0) (j : ℕ)
    (hm : Integrable id μ) (hn : Integrable id ν) :
    pay G G G j (delta μ ν) = ((∫ x, G.A j x ∂μ) - ∫ x, G.A j x ∂ν) := by
  unfold delta
  rw [pay_sub h h hb h hb j (gain_cont μ hm) (gain_cont ν hn)
    (gain_bound hm) (gain_bound hn), pay_gain h hb j μ hm,pay_gain h hb j ν hn]

theorem quotient_bounds {F : Game} (h : G.Enlarged) (hf : F.Enlarged) (hJ : 0 < G.J)
    (hm : Integrable id μ) (hn : Integrable id ν) (hj : j ∈ G.indices)
    {ε : ℝ} (hc : Shift G F j μ ν ε) (he : 0 < ε) :
    pay G G F j (delta μ ν) ≤ (F.V - G.V)/ε ∧
    (F.V - G.V)/ε ≤ pay G F F j (delta μ ν) := by
  have hu := infinite_bound finite_bound h hf hJ hm hn hj hc he.le
  unfold charge at hu
  rw [pay_scale,pay_scale] at hu
  exact ⟨(le_div_iff₀' he).mpr hu.1,(div_le_iff₀' he).mpr hu.2⟩

theorem limit_slope (h : G.bounded B) (hg : G.Enlarged) (hJ : 0 < G.J)
    (hm : Integrable id μ) (hn : Integrable id ν) (hj : j ∈ G.indices)
    {ε : ℕ → ℝ} {F : ℕ → Game} (hf : ∀ n, (F n).Enlarged)
    (hc : ∀ n, Shift G (F n) j μ ν (ε n)) (he : ∀ n, 0 < ε n)
    (hv : ∀ S ⊆ G.active, ∀ s ∈ Icc (0:ℝ) 1,
      Tendsto (fun n => (F n).v S s) atTop (𝓝 (G.v S s))) :
    Tendsto (fun n => ((F n).V - G.V)/ε n) atTop (𝓝 (pay G G G j (delta μ ν))) := by
  choose D hd using fun n => (hf n).1
  have hd' := fun n => (hf n).2.1
  have ha := fun n => (hc n).active
  have hδ : Continuous (delta μ ν) := (gain_cont μ hm).sub (gain_cont ν hn)
  have hk (x : ℝ) (hx : 0 ≤ x) : |delta μ ν x| ≤ budget μ ν :=
    (abs_sub _ _).trans (add_le_add (gain_bound hm x hx) (gain_bound hn x hx))
  have hl := pay_limit h hg.2.1 hJ j (R:=fun _ => G) (BR:=fun _ => B) (fun _ => h)
    (fun _ => hg.2.1) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => tendsto_const_nhds)
    hd hd' ha hv hδ hk
  have hu := pay_limit h hg.2.1 hJ j hd hd' (fun n => (hc n).running) ha hv
    hd hd' ha hv hδ hk
  have hx := fun n => quotient_bounds hg (hf n) hJ hm hn hj (hc n) (he n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => (hx n).1) (fun n => (hx n).2)


theorem first (hg : G.Enlarged) (hJ : 0 < G.J) : First G := by
  obtain ⟨B,h⟩ := hg.1
  intro j hj μ ν _ _ hm hn F h0 hF
  rw [← delta_pay h hg.2.1 j hm hn,hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left]
  refine Filter.tendsto_iff_seq_tendsto.mpr fun ε hε => ?_
  let e (n : ℕ) := if ε n ∈ Ioc (0:ℝ) 1 then ε n else 1
  have he (n : ℕ) : e n ∈ Ioc (0:ℝ) 1 := by
    unfold e
    split
    · assumption
    · exact ⟨zero_lt_one,le_rfl⟩
  have heq : ε =ᶠ[atTop] e := by
    filter_upwards [hε.eventually (Ioc_mem_nhdsGT zero_lt_one)] with n hn
    exact (ite_eq_left hn).symm
  have ht := (hε.mono_right nhdsWithin_le_nhds).congr' heq
  have hv (S : Set ℕ) (hS : S ⊆ G.active) (s : ℝ) (hst : s ∈ Icc (0:ℝ) 1) :
      Tendsto (fun n => (F (e n)).v S s) atTop (𝓝 (G.v S s)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hb : Tendsto (fun n => e n * budget μ ν) atTop (𝓝 0) := by
      simpa using ht.mul_const (budget μ ν)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => dist_nonneg) fun n => ?_
    rw [Real.dist_eq]
    exact v_change finite_bound hg (hF _ (he n)).1 hJ hm hn hj (hF _ (he n)).2
      (he n).1.le S hS s hst
  refine (limit_slope h hg hJ hm hn hj (ε:=e) (F:=fun n => F (e n))
    (fun n => (hF _ (he n)).1) (fun n => (hF _ (he n)).2)
    (fun n => (he n).1) hv).congr' ?_
  filter_upwards [heq] with n hn
  simp only [Function.comp_apply,slope_def_field,h0,sub_zero,hn]

end Sharp.PS.Trial
