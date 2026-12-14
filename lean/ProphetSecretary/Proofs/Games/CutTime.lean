module

public import ProphetSecretary.Proofs.Games.CutLift
public import ProphetSecretary.Proofs.Games.FiniteTime
public import ProphetSecretary.Proofs.Games.LegalOptimal

/-! The rounding estimate holds uniformly in all pending labels and all
remaining horizons. Continuity and measurability follow by passage to the
limit in the finite games, as in ps/at.tex, Lemma lem:slope. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cut
open Game
variable {G : Game} {B : ℝ}

theorem cut_subset (G : Game) (S : Set ℕ) (s : ℝ) (m : ℕ) :
    cut (G.subset S s) m = (cut G m).subset S s := by
  simp only [cut,Game.subset,Measure.restrict_smul,inter_right_comm G.active S (Iio m)]

def error (G : Game) (m : ℕ) := cutoff m + ∫ w, tail G m w ∂G.sample

theorem error_limit (h : G.bounded B) : Tendsto (error G) atTop (𝓝 0) := by
  unfold error
  simpa only [zero_add] using cutoff_tendsto.add (tail_limit h)

theorem v_estimate (h : G.bounded B) (hb : G.bonus = 0)
    (S : Set ℕ) {s : ℝ} (hs : s ∈ Icc 0 1) (m : ℕ) :
    (cut G m).v S s ≤ G.v S s ∧ G.v S s ≤ (cut G m).v S s + error G m := by
  have ht := bounded_subset h S hs
  have hu := le_cut ht hb m
  have hl := V_le ht hb m
  rw [cut_subset] at hl hu
  rw [error,← add_assoc]
  exact ⟨hl,hu.trans (add_le_add le_rfl (tail_subset h S hs m))⟩

theorem uniform_v (h : G.bounded B) (hb : G.bonus = 0) (S : Set ℕ) :
    TendstoUniformlyOn (fun m => (cut G m).v S) (G.v S) atTop (Icc 0 1) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [(error_limit h).eventually (gt_mem_nhds hε)] with m hm s hs
  obtain ⟨hl,hu⟩ := v_estimate h hb S hs m
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl)]
  exact (sub_le_iff_le_add'.mpr hu).trans_lt hm

theorem continuous_v (h : G.bounded B) (hb : G.bonus = 0) (S : Set ℕ) :
    ContinuousOn (G.v S) (Icc 0 1) :=
  (uniform_v h hb S).continuousOn (Eventually.frequently
    (.of_forall fun m => continuous_v_finite (bounded h m) hb (positive h m) S))

theorem measurable_v (h : G.bounded B) (hb : G.bonus = 0) :
    Measurable (fun z : (ℕ → Prop) × ℝ =>
      G.v {i ∈ G.active | z.1 i} (max 0 (min 1 z.2))) := by
  refine measurable_of_tendsto_metrizable
    (fun m => measurable_v_finite (bounded h m) hb (positive h m) (finite G m))
    (tendsto_pi_nhds.mpr fun z => ?_)
  have ha (m : ℕ) (s : ℝ) :
      (cut G m).v {i ∈ (cut G m).active | z.1 i} s =
      (cut G m).v {i ∈ G.active | z.1 i} s := by
    have he : (cut G m).active ∩ {i ∈ (cut G m).active | z.1 i} =
        (cut G m).active ∩ {i ∈ G.active | z.1 i} := by
      ext i
      simp only [mem_inter_iff,mem_ofPred_eq,cut]
      tauto
    simp only [v,Game.subset,he]
  simp_rw [ha]
  exact (uniform_v h hb _).tendsto_at
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem legal_opt (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J) :
    G.Legal G.optimal :=
  legal_optimal h hb hJ (measurable_v h hb)

end Sharp.PS.Cut
