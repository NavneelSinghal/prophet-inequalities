module

public import ProphetSecretary.Proofs.Games.Prize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Prophet
open Game Slots


/- The benchmark derivative in at.tex:744. Work on one bounded interval
containing all marks. Nothing here requires finite total mass of the
original stream. -/

variable {G : Game} {σ : Law} {B : ℝ}

def below (G : Game) (t : ℝ) := G.sample.real {w | G.M w ≤ t}

theorem below_mem (h : G.bounded B) (t : ℝ) : below G t ∈ Icc (0:ℝ) 1 := by
  have := sample_prob h
  exact ⟨measureReal_nonneg,by simp [below]⟩

theorem below_meas (h : G.bounded B) : Measurable (below G) := by
  have := sample_prob h
  have hm : Monotone (below G) := fun _ _ ht => measureReal_mono (fun _ hw => le_trans hw ht)
  exact hm.measurable

private theorem ind_int {α : Type} [MeasurableSpace α] {μ : Measure α}
    {p : α → Prop} (hp : MeasurableSet {x | p x}) :
    (∫ x, ind (p x) ∂μ) = μ.real {x | p x} := by
  convert integral_indicator_one (μ:=μ) hp using 1
  simp [ind,indicator]

private theorem weighted (h : G.bounded B) {f : ℝ → ℝ} (hf : Measurable f)
    (hu : ∀ t, f t ∈ Icc (0:ℝ) 1) :
    (∫ w, ∫ t in Icc (0:ℝ) B, ind (G.M w ≤ t) * f t ∂volume ∂G.sample) =
      ∫ t in Icc (0:ℝ) B, below G t * f t := by
  have := sample_prob h
  have hi : Integrable (fun z : Sample × ℝ => ind (G.M z.1 ≤ z.2) * f z.2)
      (G.sample.prod (volume.restrict (Icc 0 B))) := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact ((Measurable.ite (measurableSet_le (G.measurable_M.comp measurable_fst)
        measurable_snd) measurable_const measurable_const).mul
          (hf.comp measurable_snd)).aestronglyMeasurable
    · filter_upwards with z
      simp only [ind]
      split
      · rw [one_mul,Real.norm_of_nonneg (hu _).1]
        exact (hu _).2
      · simp
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with t
  rw [integral_mul_const,ind_int (measurableSet_le G.measurable_M measurable_const)]
  rfl

theorem benchmark (h : G.bounded B) :
    G.P = G.J+B - ∫ t in Icc (0:ℝ) B, below G t := by
  have := sample_prob h
  have hi := weighted h (f:=fun _ => 1) measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩)
  simp only [mul_one] at hi
  have he : (∫ t in Icc (0:ℝ) B, below G t) = B-∫ w, G.M w ∂G.sample := by
    have he := integral_sub (integrable_const B) (integrable_M h)
    rw [integral_const,probReal_univ,one_smul] at he
    rw [← hi,← he]
    apply integral_congr_ae
    filter_upwards [M_le h] with w hw
    rw [ind_int (p:=fun t => G.M w ≤ t) measurableSet_Ici,measureReal_restrict_apply
      (show MeasurableSet {t | G.M w ≤ t} from measurableSet_Ici)]
    have hs : {t : ℝ | G.M w ≤ t} ∩ Icc (0:ℝ) B = Icc (G.M w) B := by
      ext t
      exact ⟨fun ht => ⟨ht.1,ht.2.2⟩,fun ht => ⟨ht.1,(G.M_nonneg w).trans ht.1,ht.2⟩⟩
    rw [hs,volume_real_Icc_of_le hw]
  rw [he,Game.P]
  ring

private theorem excess_at (h : G.bounded B) {y : ℝ} (hy : y ≤ B) :
    G.excess 0 y = ∫ t in Icc (0:ℝ) B, below G t * ind (t < y) := by
  have hf : Measurable (fun t => ind (t < y)) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
  have hu (t : ℝ) : ind (t < y) ∈ Icc (0:ℝ) 1 := by unfold ind; split <;> simp
  rw [← weighted h hf hu]
  rw [show G.excess 0 y = ∫ w, pos (y-G.M w) ∂G.sample by simp [excess,rivals,M]]
  apply integral_congr_ae
  filter_upwards with w
  have he (t : ℝ) : ind (G.M w ≤ t)*ind (t < y) = ind (t ∈ Ico (G.M w) y) := by
    simp only [ind,mem_Ico]
    split_ifs <;> simp_all
  change pos (y-G.M w) = _
  simp_rw [he]
  rw [ind_int (p:=fun t => t ∈ Ico (G.M w) y) measurableSet_Ico]
  change _ = (volume.restrict (Icc 0 B)).real (Ico (G.M w) y)
  rw [measureReal_restrict_apply measurableSet_Ico,
    inter_eq_left.mpr (show Ico (G.M w) y ⊆ Icc 0 B from fun _ ht =>
      ⟨(G.M_nonneg w).trans ht.1,ht.2.le.trans hy⟩),volume_real_Ico]
  rfl

theorem excess_tail (h : G.bounded B) (hσ : positiveMarks σ B) :
    (∫ y, G.excess 0 y ∂σ) = ∫ t in Icc (0:ℝ) B, below G t * σ.real (Ioi t) := by
  have : IsFiniteMeasure σ := ⟨hσ.1⟩
  have hi : Integrable (fun z : ℝ × ℝ => below G z.2 * ind (z.2 < z.1))
      (σ.prod (volume.restrict (Icc 0 B))) := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (((below_meas h).comp measurable_snd).mul
        (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
          measurable_const measurable_const)).aestronglyMeasurable
    · filter_upwards with z
      simp only [ind]
      split
      · rw [mul_one,Real.norm_of_nonneg (below_mem h _).1]
        exact (below_mem h _).2
      · simp
  rw [integral_congr_ae (hσ.2.mono fun _ hy => excess_at h hy.2),
    integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with t
  rw [integral_const_mul,ind_int measurableSet_Ioi]
  rfl

end Sharp.PS.Prophet
