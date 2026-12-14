module

public import ProphetSecretary.Proofs.Prices.AreaStrictPrice
public import ProphetSecretary.Proofs.Games.TrialSurvivalPath
import Mathlib.Tactic.Linarith

/-! Any prescribed finite schedule of pending labels has positive probability
at interior times. The independent schedule coupling of lift.tex puts
the same schedule on paths that survive to the given time. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Area
open Game PS

variable {E : Normal} {x t : ℝ} {S : Set ℕ}

theorem alpha_lower (h : E.valid) : E.q ≤ E.G.α 1 := by
  have hb := h.2.2.2.1
  have := sample_prob hb
  have mp : MeasurePreserving (Pending.project E.ordinary.active) E.G.sample E.ordinary.sample :=
    Pending.project_map hb (fun _ hi => hi.1)
  have hm : MeasurableSet {w | E.ordinary.M w = 0} :=
    measurableSet_eq_fun E.ordinary.measurable_M measurable_const
  have he (w : Sample) : E.ordinary.events (Pending.project E.ordinary.active w) =
      E.ordinary.events w := by
    unfold events
    congr 1
    exact image_congr fun i hi => by simp [Pending.project,Pending.mark,hi]
  refine le_trans (mp.measureReal_preimage hm.nullMeasurableSet).symm.le
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [amounts_bounded hb] with w hw hx
  change E.ordinary.M (Pending.project E.ordinary.active w) = 0 at hx
  rw [M,he] at hx
  rintro e ⟨⟨he,hj⟩,hp⟩
  have ho : e ∈ E.ordinary.events w := by
    rcases he with ⟨i,hi,rfl⟩|⟨p,hq,rfl⟩
    · exact Or.inl ⟨i,⟨hi,hj.resolve_left one_ne_zero⟩,rfl⟩
    · exact Or.inr ⟨p,hq,rfl⟩
  have hu : amount e ≤ 0 := (Cut.mem_event_le
    (fun _ ha => hw _ (Contact.sub_events E.G 1 w ha)) hb.1 ho).trans_eq hx
  have hlo : 0 ≤ remaining e * E.G.J := mul_nonneg (le_max_left _ _) hb.2.1
  exact False.elim ((hlo.trans_lt ((wait_le_price hb h.1.1.2.1 _ e).trans_lt hp)).not_ge hu)

private def schedule (E : Normal) (S : Set ℕ) (t : ℝ) (m : ℕ) :=
  {w : Sample | ∀ i < m, i ∈ E.ordinary.pending w t ↔ i ∈ S}

private theorem prefix_pos (h : E.valid) (hS : S ⊆ E.ordinary.active)
    (ht : t ∈ Ioo (0:ℝ) 1) (m : ℕ) : 0 < E.G.sample (schedule E S t m) := by
  have := clocks_prob h.2.2.2.1
  have := batches_prob h.2.2.2.1
  let A (i : ℕ) := if i ∈ S then Ioc t 1 else Ioc 0 t
  have hm (i : ℕ) : MeasurableSet (A i) := by unfold A; split <;> exact measurableSet_Ioc
  have hp (i : ℕ) : 0 < uniform (A i) := by
    have hs : A i ⊆ Ioc (0:ℝ) 1 := by
      unfold A
      split
      · exact Ioc_subset_Ioc ht.1.le le_rfl
      · exact Ioc_subset_Ioc le_rfl ht.2.le
    rw [uniform,Measure.restrict_apply (hm i),inter_eq_left.mpr hs]
    unfold A
    split
    · rw [Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht.2)
    · rw [Real.volume_Ioc,sub_zero]
      exact ENNReal.ofReal_pos.mpr ht.1
  let T (i : ℕ) : Set (ℝ × ℝ) := Prod.fst ⁻¹' A i
  have hm' (i : ℕ) : MeasurableSet (T i) := measurable_fst (hm i)
  let U := (↑(Finset.range m) : Set ℕ).pi T
  have hu : 0 < Measure.infinitePi E.G.clocks U := by
    unfold U
    rw [Measure.infinitePi_pi _ (fun i _ => hm' i)]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    exact ((clock_fst h.2.2.2.1 i).measure_preimage (hm i).nullMeasurableSet).trans_ne (hp i).ne'
  have mp : MeasurePreserving Prod.fst E.G.sample (Measure.infinitePi E.G.clocks) :=
    measurePreserving_fst
  refine lt_of_lt_of_le (b := E.G.sample (Prod.fst ⁻¹' U)) ?_ (measure_mono ?_)
  · rwa [mp.measure_preimage (MeasurableSet.pi (Finset.range m).countable_toSet
      (fun i _ => hm' i)).nullMeasurableSet]
  intro w hw i hi
  have he : (w.1 i).1 ∈ A i := hw i (Finset.mem_range.mpr hi)
  unfold A at he
  by_cases his : i ∈ S
  · rw [ite_eq_left his] at he
    exact iff_of_true ⟨hS his,he.1⟩ his
  rw [ite_eq_right his] at he
  exact iff_of_false (fun hx => he.2.not_gt hx.2) his

private theorem close (h : E.valid) (ht : t ∈ Ioo (0:ℝ) 1)
    (hp : E.G.v S (1-t) ∈ Ioo E.d x) :
    ∃ m, ∀ w ∈ schedule E S t m, E.G.W 1 t w ∈ Ioo E.d x := by
  have hh := Cut.error_limit h.2.2.2.1
  obtain ⟨m,hl,hu⟩ := ((hh.eventually (gt_mem_nhds (sub_pos.mpr hp.1))).and
    (hh.eventually (gt_mem_nhds (sub_pos.mpr hp.2)))).exists
  have hs : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2.le,sub_le_self _ ht.1.le⟩
  refine ⟨m,fun w hw => ?_⟩
  let T := E.ordinary.pending w t
  have he : (Cut.cut E.G m).active ∩ T = (Cut.cut E.G m).active ∩ S := by
    ext i
    exact and_congr_right (fun hi => hw i hi.2)
  have he' : (Cut.cut E.G m).v T (1-t) = (Cut.cut E.G m).v S (1-t) := by
    simp only [v,Game.subset,he]
  obtain ⟨hl₁,hu₁⟩ := Cut.v_estimate h.2.2.2.1 h.1.1.2.1 S hs m
  obtain ⟨hl₂,hu₂⟩ := Cut.v_estimate h.2.2.2.1 h.1.1.2.1 T hs m
  change E.G.v T (1-t) ∈ Ioo E.d x
  constructor <;> linarith

theorem reach_inside (h : E.valid) (hS : S ⊆ E.ordinary.active) (ht : t ∈ Ioo (0:ℝ) 1)
    (hp : E.G.v S (1-t) ∈ Ioo E.d x) :
    0 < E.G.sample {w | E.G.H 1 t w ∧ E.G.W 1 t w ∈ Ioo E.d x} := by
  have := sample_prob h.2.2.2.1
  have hq : 0 < E.q := h.2.2.2.2.2.2.2.2.2.2.1.1
  have ha : 0 < E.G.sample {w | E.G.H 1 1 w} :=
    (ENNReal.toReal_pos_iff.mp (hq.trans_le (alpha_lower h))).1
  obtain ⟨m,hm⟩ := close h ht hp
  have ht' : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
  have hpos := pos_iff_ne_zero.mpr (mul_ne_zero ha.ne' (prefix_pos h hS ht m).ne')
  rw [← Measure.prod_prod] at hpos
  refine hpos.trans_le (le_trans (measure_mono_ae ?_)
    ((Survival.path_map h.2.2.2.1 ht').measure_preimage_le _))
  filter_upwards [(measurePreserving_fst (ν := E.G.sample)).quasiMeasurePreserving.ae
    (times_ae h.2.2.2.1)] with z hz hmem
  refine ⟨Survival.path_reaches h.2.2.2.1 ht' hz z.2 1 hmem.1,hm _ ?_⟩
  intro i hi
  have he := congrFun (Survival.pending_path hz ht' 1 z.2) i
  rw [observedPending,observedPending,decide_eq_decide] at he
  exact he.trans (hmem.2 i hi)

end Sharp.Prices.Area
