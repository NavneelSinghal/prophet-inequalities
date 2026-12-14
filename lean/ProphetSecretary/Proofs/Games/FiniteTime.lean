module

public import ProphetSecretary.Proofs.Games.SlotsRate
public import ProphetSecretary.Proofs.Games.ClipReach
import Mathlib.Tactic.Linarith

/-! Continuity in the remaining time when the stream has finite mass.
For a fixed set of pending labels, changes to the time horizon affect both
the stream rate and the running reward. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud

namespace Sharp.Game
variable {G : Game} {B : ℝ}

theorem bounded_J (h : G.bounded B) {J : ℝ} (hJ : 0 ≤ J) :
    {G with J := J}.bounded B :=
  ⟨h.1,hJ,h.2.2⟩

private theorem V_le_change_J (h : G.bounded B) {J : ℝ} (hJ : 0 ≤ J) :
    G.V ≤ {G with J := J}.V + |G.J-J| := by
  let F := {G with J := J}
  have := sample_prob h
  refine csSup_le ⟨_,wait,G.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  have hr' : F.Legal r := hr
  let f := fun z => F.score (F.play r z)
  have hi : Integrable f (uniform.prod G.sample) := integrable_score (bounded_J h hJ) hr'
  refine le_trans ?_ (add_le_add (value_le_V (bounded_J h hJ) hr') le_rfl)
  change G.value r ≤ F.value r + |G.J-J|
  have he : G.value r ≤ ∫ z, f z + |G.J-J| ∂uniform.prod G.sample := by
    refine integral_mono_ae (integrable_score h hr) (hi.add (integrable_const _)) ?_
    filter_upwards [PS.Clip.elapsed_range h r] with z hz
    have hu := (mul_le_mul_of_nonneg_right (le_abs_self (G.J-J)) hz.1).trans
      (mul_le_of_le_one_right (abs_nonneg _) hz.2)
    change G.score (G.play r z) ≤ F.score (G.play r z) + |G.J-J|
    simp only [score,F]
    linarith only [hu]
  rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul] at he
  exact he

theorem V_change_J (h : G.bounded B) {J : ℝ} (hJ : 0 ≤ J) :
    |G.V - {G with J := J}.V| ≤ |G.J-J| := by
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr (V_le_change_J h hJ),?_⟩
  rw [abs_sub_comm G.J]
  exact sub_le_iff_le_add'.mpr (V_le_change_J (bounded_J h hJ) h.2.1)

theorem v_finite_estimate (h : G.bounded B) (hb : G.bonus = 0)
    (hν : positiveMarks G.ν B) (S : Set ℕ) {r s : ℝ}
    (hr : r ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    |G.v S r - G.v S s| ≤ (G.J + (B+G.J)*G.ν.real univ) * |r-s| := by
  let F := {G.subset S 0 with J := s*G.J}
  have hj := mul_nonneg hs.1 h.2.1
  have hf : F.bounded B := bounded_J (bounded_subset h S ⟨le_rfl,zero_le_one⟩) hj
  have he (t : ℝ) :
      F.addStream (ENNReal.ofReal t • G.ν) = {G.subset S t with J := s*G.J} := by
    simp [F,subset,addStream]
  have hstream := V_scaledStream hf hν hb hr.1 hs.1
  rw [he, he] at hstream
  rw [add_mul]
  refine (abs_sub_le (G.v S r) {G.subset S r with J := s*G.J}.V (G.v S s)).trans
    (add_le_add ?_ (hstream.trans ?_))
  · refine (V_change_J (bounded_subset h S hr) hj).trans_eq ?_
    change |r*G.J-s*G.J| = _
    rw [← sub_mul, abs_mul, abs_of_nonneg h.2.1, mul_comm]
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_of_le_one_left h.2.1 hs.2)) measureReal_nonneg) (abs_nonneg _)

theorem continuous_v_finite (h : G.bounded B) (hb : G.bonus = 0)
    (hν : positiveMarks G.ν B) (S : Set ℕ) :
    ContinuousOn (G.v S) (Icc 0 1) := by
  let K : ℝ≥0 := ⟨G.J + (B+G.J)*G.ν.real univ,
    add_nonneg h.2.1 (mul_nonneg (add_nonneg h.1 h.2.1) measureReal_nonneg)⟩
  refine (LipschitzOnWith.of_dist_le_mul (K := K) ?_).continuousOn
  intro r hr s hs
  rw [Real.dist_eq, Real.dist_eq]
  exact v_finite_estimate h hb hν S hr hs

/-- For a finite active set the value only needs a finite vector of
indicators. On each fixed vector it is continuous in the time coordinate. -/
theorem measurable_v_finite (h : G.bounded B) (hb : G.bonus = 0)
    (hν : positiveMarks G.ν B) (hf : G.active.Finite) :
    Measurable (fun z : (ℕ → Prop) × ℝ =>
      G.v {i ∈ G.active | z.1 i} (max 0 (min 1 z.2))) := by
  let := hf.fintype
  let pending (p : G.active → Prop) := {i | ∃ hi : i ∈ G.active, p ⟨i,hi⟩}
  let clock (s : ℝ) := max 0 (min 1 s)
  have hc : Continuous clock := continuous_const.max (continuous_const.min continuous_id)
  have ht (s : ℝ) : clock s ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hm : Measurable (fun z : (G.active → Prop) × ℝ => G.v (pending z.1) (clock z.2)) :=
    measurable_from_prod_countable_right fun p =>
      ((continuous_v_finite h hb hν (pending p)).comp_continuous hc ht).measurable
  have hp : Measurable (fun z : (ℕ → Prop) × ℝ => fun i : G.active => z.1 i) :=
    Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_fst
  simpa only [pending,clock,Function.comp_def,exists_prop]
    using hm.comp (hp.prodMk measurable_snd)

end Sharp.Game
