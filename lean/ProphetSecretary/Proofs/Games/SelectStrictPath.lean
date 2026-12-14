module

public import ProphetSecretary.Proofs.Games.SelectCompare
public import ProphetSecretary.Proofs.Games.CalLabelLaw
public import ProphetSecretary.Proofs.Games.FirstWaitBase

/-! Withholding a selected label strictly lengthens the time during
which an extra offer can be considered. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Select
open Game

variable {G : Game} {i : ℕ} {B : ℝ}

def lifetime (G : Game) (j : ℕ) (w : Sample) := ∫ t, ind (G.H j t w) ∂uniform

private theorem lower (h : G.Extremal) (j : ℕ) (w : Sample)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hr : G.H j t w) : t ≤ lifetime G j w := by
  obtain ⟨B,hb⟩ := h.1.1
  have hm : Measurable (fun u => ind (G.H j u w)) :=
    Measurable.ite (measurableSet_setOfPred.mpr
      ((measurable_H hb h.1.2.1 j).comp measurable_prodMk_left)) measurable_const measurable_const
  have hi : Integrable (fun u => ind (G.H j u w)) uniform := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun u => ?_)
    unfold ind
    split <;> simp
  have he : (∫ u, (Iic t).indicator (fun _ => (1:ℝ)) u ∂uniform) = t := by
    rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,mul_one,uniform,measureReal_restrict_apply measurableSet_Iic,
      inter_comm,Ioc_inter_Iic,min_eq_right ht.2,Real.volume_real_Ioc_of_le ht.1,sub_zero]
  refine he.ge.trans (integral_mono ((integrable_const _).indicator measurableSet_Iic) hi ?_)
  intro u
  by_cases hu : u ≤ t
  · have hh : G.H j u w := fun a ha => hu.trans (hr _ ha)
    simp [indicator,hu,ind,hh]
  · simp [indicator,hu,ind]
    split <;> simp

private theorem eligible_sub (h : G.Extremal) (j : ℕ) (w : Sample) :
    eligible G.optimal 0 {a ∈ G.events w | j = 0 ∨ source a ≠ j} ⊆
      eligible G.optimal 0 (G.events w) := by
  obtain ⟨B,hb⟩ := h.1.1
  rintro a ⟨⟨ha,_⟩,hp⟩
  refine ⟨ha,lt_of_le_of_lt ?_ hp⟩
  have hs : remaining a ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  refine v_mono hb hs ?_
  rintro i ⟨hi,hj,hl⟩
  exact ⟨hi,hj,fun b hb => hl b ⟨hb.1.1,hb.2⟩⟩

/-- Only finitely many eligible offers can occur before any fixed
time strictly less than one. Hence, after removing a selected label,
there is an interval of positive length before any other possible stop. -/
theorem lifetime_path (h : G.Extremal) (i : ℕ) (hi : i ∈ G.active) :
    ∀ᵐ w ∂G.sample, elapsed (G.picked w) ∈ Icc (0:ℝ) 1 ∧
      elapsed (G.picked w) ≤ lifetime G (i+1) w ∧
      (w ∈ Cal.Label.chosen G i univ → elapsed (G.picked w) < lifetime G (i+1) w) := by
  obtain ⟨B,hb⟩ := h.1.1
  have := sample_prob hb
  obtain ⟨u,hu⟩ := (Measure.ae_ae_of_ae_prod (Cut.legal_opt hb h.1.2.1 h.2.1).2.2).exists
  filter_upwards [hu,times_ae hb,First.times_lt_one hb,times_distinct hb,
    finite_optimal_before hb h.1.2.1 h.2.1] with w hw ht ht' hd hf
  let E := eligible G.optimal 0 (G.events w)
  have he : elapsed (G.picked w) ∈ Icc (0:ℝ) 1 := by
    rcases (show G.picked w ∈ G.events w ∨ G.picked w = expiry from
      G.play_mem_or_expiry G.optimal (0,w)) with hh|hh
    · exact ⟨le_min zero_le_one (ht _ hh).1.le,min_le_left _ _⟩
    · simp [hh,elapsed,expiry]
  have hmin : ∀ a ∈ E, elapsed (G.picked w) ≤ a.1 := by
    intro a ha
    obtain ⟨b,hb⟩ := hw ⟨a,ha⟩
    have hh : firstIn E b := hb
    have huq : ∃! c, firstIn E c :=
      ⟨b,hh,fun c hc => hd hc.1.1 hh.1.1 (le_antisymm (hc.2 _ hh.1) (hh.2 _ hc.1))⟩
    change min 1 (first E).1 ≤ _
    rw [first,dite_eq_left huq]
    exact (min_le_right _ _).trans (huq.exists.choose_spec.2 _ ha)
  have hr : G.H 0 (elapsed (G.picked w)) w := by
    simpa [H,E] using hmin
  have hj : i+1 ∈ G.indices := Or.inr ⟨i,hi,rfl⟩
  refine ⟨he,lower h _ _ he (H_le h _ hj _ _ hr),?_⟩
  rintro ⟨hne,hj',_⟩
  have hmem : G.picked w ∈ G.events w :=
    (G.play_mem_or_expiry G.optimal (0,w)).resolve_right hne
  have htime := ht' _ hmem
  rw [elapsed,min_eq_right htime.le]
  let D := eligible G.optimal 0 {a ∈ G.events w | i+1 = 0 ∨ source a ≠ i+1}
  have sub : D ⊆ E := eligible_sub h _ _
  have lt (a) (ha : a ∈ D) : (G.picked w).1 < a.1 := by
    have hl := hmin a (sub ha)
    rw [elapsed,min_eq_right htime.le] at hl
    exact hl.lt_of_ne fun hq => ha.1.2.resolve_left (Nat.succ_ne_zero i)
      ((hd hmem ha.1.1 hq) ▸ hj')
  obtain ⟨v,hv,hv'⟩ := exists_between htime
  have hfin : {a ∈ D | a.1 ≤ v}.Finite :=
    (hf 0 v hv').subset fun _ ha => ⟨sub ha.1,ha.2⟩
  by_cases hn : {a ∈ D | a.1 ≤ v}.Nonempty
  · obtain ⟨a,⟨ha,hav⟩,hmin'⟩ := exists_min_image _ Prod.fst hfin hn
    refine (lt a ha).trans_le (lower h _ _ (Ioc_subset_Icc_self (ht _ ha.1.1)) ?_)
    intro b hb'
    rcases le_total b.1 v with hh|hh
    · exact hmin' b ⟨hb',hh⟩
    · exact hav.trans hh
  · exact hv.trans_le (lower h _ _ ⟨(ht _ hmem).1.le.trans hv.le,hv'.le⟩
      fun a ha => le_of_not_ge fun hav => hn ⟨a,ha,hav⟩)

end Sharp.PS.Select
