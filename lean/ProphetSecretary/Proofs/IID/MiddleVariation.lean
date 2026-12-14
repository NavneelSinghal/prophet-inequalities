module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! Transfer a parameter derivative through a time step. A first Grönwall
estimate controls distances of states and the sizes of difference quotients.
The uniform continuity of the state derivative on the compact cylinder
makes these quotients approximate solutions of the variational equation.
A second Grönwall estimate gives convergence at the endpoint. -/

@[expose] public section
noncomputable section
open Real Set Filter Metric
open scoped NNReal Topology
namespace Sharp.IID.Middle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b l₀ : ℝ} {D : Set E} {F : ℝ → E → E} {A : ℝ → E → E →L[ℝ] E}
  {y : ℝ → ℝ → E} {p : ℝ → E}

private theorem right_deriv {x : ℝ → E} {v : E} {t : ℝ} (ht : t ∈ Ico a b)
    (h : HasDerivWithinAt x v (Icc a b) t) : HasDerivWithinAt x v (Ici t) t :=
  h.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE ht.2)
    (Icc_subset_Icc ht.1 le_rfl))

private theorem remainder (hD : IsCompact D) (hconv : Convex ℝ D)
    (hF : ∀ t ∈ Icc a b, ∀ z ∈ D, HasFDerivAt (F t) (A t z) z)
    (hA : ContinuousOn (Function.uncurry A) (Icc a b ×ˢ D)) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Icc a b, ∀ u ∈ D, ∀ v ∈ D, dist v u < δ →
      ‖F t v - F t u - A t u (v-u)‖ ≤ ε * ‖v-u‖ := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hD).uniformContinuousOn_of_continuous hA) ε he
  refine ⟨δ,hδ,fun t ht u hu' v hv hvu => ?_⟩
  have hb (z) (hz : z ∈ D ∩ ball u δ) : ‖A t z - A t u‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hu (t,z) ⟨ht,hz.1⟩ (t,u) ⟨ht,hu'⟩
      (by simpa [Prod.dist_eq,hδ] using max_lt hδ (mem_ball.mp hz.2))).le
  exact (hconv.inter (convex_ball u δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z (hz : z ∈ D ∩ ball u δ) => (hF t ht z hz.1).hasFDerivWithinAt) hb
    ⟨hu',mem_ball_self hδ⟩ ⟨hv,mem_ball.mpr hvu⟩

private theorem gronwall_small (K M h : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ η > 0, gronwallBound η K (η*M) h < ε := by
  have hc : Continuous (fun x => gronwallBound x K (x*M) h) := by
    by_cases hk : K = 0
    · simp only [gronwallBound,ite_eq_left hk]
      exact continuous_id'.add ((continuous_id'.mul continuous_const).mul continuous_const)
    · simp only [gronwallBound,ite_eq_right hk]
      exact (continuous_id'.mul continuous_const).add
        (((continuous_id'.mul continuous_const).div_const _).mul continuous_const)
  have ht : Tendsto (fun x => gronwallBound x K (x*M) h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul,gronwallBound_ε0_δ0] using
      (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hu : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (hu.and (ht.eventually (gt_mem_nhds he))).exists

private theorem flow_dist {K : ℝ≥0}
    (hL : ∀ t ∈ Icc a b, LipschitzOnWith K (F t) D)
    {u v : ℝ → E}
    (hu : ∀ t ∈ Icc a b, u t ∈ D ∧ HasDerivWithinAt u (F t (u t)) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, v t ∈ D ∧ HasDerivWithinAt v (F t (v t)) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    dist (u t) (v t) ≤ dist (u a) (v a) * exp (K * (b-a)) := by
  have he := dist_le_of_trajectories_ODE_of_mem (v := F) (s := fun _ => D)
    (f := u) (g := v) (K := K) (a := a) (b := b)
    (fun s hs => hL s (Ico_subset_Icc_self hs))
    (fun s hs => (hu s hs).2.continuousWithinAt)
    (fun s hs => right_deriv hs (hu s (Ico_subset_Icc_self hs)).2)
    (fun s hs => (hu s (Ico_subset_Icc_self hs)).1)
    (fun s hs => (hv s hs).2.continuousWithinAt)
    (fun s hs => right_deriv hs (hv s (Ico_subset_Icc_self hs)).2)
    (fun s hs => (hv s (Ico_subset_Icc_self hs)).1) le_rfl t ht
  exact he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) K.2)) dist_nonneg)

/-- Parameter differentiation of a flow in a compact convex state space.
The field may be time dependent. Additional constant coordinates can encode
parameters in the field itself. Only the state derivative needs to be
jointly continuous. -/
theorem variation (hab : a ≤ b) (hD : IsCompact D) (hconv : Convex ℝ D)
    (hF : ∀ t ∈ Icc a b, ∀ z ∈ D, HasFDerivAt (F t) (A t z) z)
    (hA : ContinuousOn (Function.uncurry A) (Icc a b ×ˢ D))
    (hy : ∀ᶠ l in 𝓝 l₀, ∀ t ∈ Icc a b, y l t ∈ D ∧
      HasDerivWithinAt (y l) (F t (y l t)) (Icc a b) t)
    (hp : ∀ t ∈ Icc a b, HasDerivWithinAt p (A t (y l₀ t) (p t)) (Icc a b) t)
    (ha : HasDerivAt (fun l => y l a) (p a) l₀) :
    HasDerivAt (fun l => y l b) (p b) l₀ := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hD).exists_bound_of_continuousOn hA
  let K : ℝ≥0 := ⟨|B|, abs_nonneg B⟩
  have hk (t) (ht : t ∈ Icc a b) (z) (hz : z ∈ D) : ‖A t z‖ ≤ (K : ℝ) :=
    (hB (t,z) ⟨ht,hz⟩).trans (le_abs_self B)
  have hL (t) (ht : t ∈ Icc a b) : LipschitzOnWith K (F t) D :=
    hconv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := A t)
      (fun z hz => (hF t ht z hz).hasFDerivWithinAt)
      (fun z hz => NNReal.coe_le_coe.mp (hk t ht z hz))
  have h₀ := hy.self_of_nhds
  let R := exp (K * (b-a))
  let M := (‖p a‖+1) * R
  let q := fun l t => (l-l₀)⁻¹ • (y l t - y l₀ t)
  have hq : Tendsto (fun l => q l a) (𝓝[≠] l₀) (𝓝 (p a)) := by
    exact (hasDerivAt_iff_tendsto_slope.mp ha).congr'
      (.of_forall fun l => slope_def_module (fun s => y s a) l₀ l)
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε he
  obtain ⟨η,hη,hg⟩ := gronwall_small K M (b-a) he
  obtain ⟨δ,hδ,hr⟩ := remainder hD hconv hF hA hη
  have hu : Tendsto (fun l => dist (y l a) (y l₀ a) * R) (𝓝[≠] l₀) (𝓝 0) := by
    simpa only [dist_self,zero_mul] using
      ((ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).dist
        (tendsto_const_nhds (x := y l₀ a))).mul_const R
  filter_upwards [hy.filter_mono nhdsWithin_le_nhds, hu.eventually (gt_mem_nhds hδ),
    Metric.tendsto_nhds.mp hq η hη,
    hq.norm.eventually (gt_mem_nhds (lt_add_one ‖p a‖))] with l hl hclose hinit hsize
  change dist (q l b) (p b) < ε
  have hdist (t) (ht : t ∈ Icc a b) :
      dist (y l t) (y l₀ t) ≤ dist (y l a) (y l₀ a) * R := flow_dist hL hl h₀ ht
  have hM (t) (ht : t ∈ Icc a b) : ‖q l t‖ ≤ M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsize.le (exp_pos _).le)
    simp only [q, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hdist t ht)
      (norm_nonneg _)
  let d := fun t => (l-l₀)⁻¹ • (F t (y l t) - F t (y l₀ t))
  have hd (t) (ht : t ∈ Icc a b) : HasDerivWithinAt (q l) (d t) (Icc a b) t :=
    (((hl t ht).2).fun_sub (h₀ t ht).2).fun_const_smul _
  have hb (t) (ht : t ∈ Icc a b) :
      dist (d t) (A t (y l₀ t) (q l t)) ≤ η*M := by
    have hu := hr t ht _ (h₀ t ht).1 _ (hl t ht).1 ((hdist t ht).trans_lt hclose)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hM t ht) hη.le)
    unfold d q
    rw [dist_eq_norm, map_smul, ← smul_sub, norm_smul, norm_smul, mul_left_comm η]
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  let G := fun t => A t (y l₀ t)
  have hg' := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun t => G t) (s := fun _ => univ) (K := K) (f := q l) (g := p)
    (f' := d) (g' := fun t => G t (p t)) (a := a) (b := b) (εf := η*M) (εg := 0)
    (fun t ht => (ContinuousLinearMap.lipschitzWith_of_opNorm_le
      (hk t (Ico_subset_Icc_self ht) _ (h₀ t (Ico_subset_Icc_self ht)).1)).lipschitzOnWith)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => right_deriv ht (hd t (Ico_subset_Icc_self ht)))
    (fun t ht => hb t (Ico_subset_Icc_self ht)) (fun _ _ => mem_univ _)
    (fun t ht => (hp t ht).continuousWithinAt)
    (fun t ht => right_deriv ht (hp t (Ico_subset_Icc_self ht)))
    (fun t _ => (dist_self _).le) (fun _ _ => mem_univ _) hinit.le b (right_mem_Icc.mpr hab)
  rw [add_zero] at hg'
  exact hg'.trans_lt hg

end Sharp.IID.Middle
