module

public import ProphetSecretary.Proofs.Games.Refresh
public import ProphetSecretary.Proofs.Games.Pending
public import ProphetSecretary.Proofs.Games.CountPath

/-! The virtual run in at:clip. Withhold label i up to a fresh independent
time. Before this time the new run has at least as many pending labels.
If the old run lasts until that time, the new run does too. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Clip
open Game
variable {G : Game} {B : ℝ} {w : Sample}

theorem refresh_before (G : Game) (i : ℕ) (p : ℝ × ℝ) (w : Sample) {e : Event}
    (he : e ∈ G.events (refresh i p w)) (ht : e.1 < p.1) : e ∈ G.events w := by
  rcases he with ⟨j,hj,rfl⟩|⟨q,hq,rfl⟩
  · have hn : j ≠ i := by rintro rfl; simp [refresh] at ht
    exact Or.inl ⟨j,hj,by simp [refresh,hn]⟩
  · exact Or.inr ⟨q,hq,rfl⟩

theorem virtual (h : G.bounded B) (hf : (G.events w).Finite)
    (hi : (G.events w).InjOn Prod.fst) (i : ℕ) (p : ℝ × ℝ) (z : ℝ)
    (ht : p.1 ≤ elapsed (G.play G.optimal (z,w))) :
    p.1 ≤ elapsed (G.play G.optimal (z,refresh i p w)) := by
  have hp := ht.trans (min_le_left _ _)
  apply le_min hp
  by_contra! htime
  let E := G.events w
  let D := G.events (refresh i p w)
  let a := G.play G.optimal (z,refresh i p w)
  have he : a ∈ eligible G.optimal z D := by
    unfold a play first
    split_ifs with ha
    · exact ha.exists.choose_spec.1
    · exfalso
      unfold play first at htime
      rw [dite_eq_right ha] at htime
      change (2:ℝ) < p.1 at htime
      linarith
  have ha : a ∈ eligible G.optimal z E := by
    refine ⟨refresh_before _ i p w he.1 htime,?_⟩
    change G.price _ _ < amount a
    refine lt_of_le_of_lt ?_ he.2
    apply v_mono h ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    rintro j ⟨ha,hj,hu⟩
    refine ⟨ha,hj,fun b hb => hu b ⟨refresh_before G i p w hb.1 (hb.2.trans htime),hb.2⟩⟩
  have hfin : (eligible G.optimal z E).Finite := hf.subset (fun _ x => x.1)
  rcases Late.first_cases hfin (hi.mono fun _ x => x.1) with ⟨hh,_⟩|hh
  · rw [hh] at ha
    exact ha
  · exact htime.not_ge ((hh.2 _ ha).trans' (ht.trans (min_le_right _ _)))


theorem elapsed_meas {r : Policy} (hr : G.Legal r) :
    Measurable (fun z => elapsed (G.play r z)) :=
  measurable_const.min hr.1.fst

theorem elapsed_range (h : G.bounded B) (r : Policy) :
    ∀ᵐ z ∂uniform.prod G.sample, elapsed (G.play r z) ∈ Icc (0:ℝ) 1 := by
  have := sample_prob h
  filter_upwards [(measurePreserving_snd (μ := uniform)).quasiMeasurePreserving.ae
    (times_ae h)] with z hz
  rcases G.play_mem_or_expiry r z with he|he
  · exact ⟨le_min zero_le_one (hz _ he).1.le,min_le_left _ _⟩
  · simp [he,elapsed,expiry]

theorem elapsed_int (h : G.bounded B) {r : Policy} (hr : G.Legal r) :
    Integrable (fun z => elapsed (G.play r z)) (uniform.prod G.sample) := by
  have := sample_prob h
  refine (integrable_const (1:ℝ)).mono' (elapsed_meas hr).aestronglyMeasurable ?_
  filter_upwards [elapsed_range h r] with z hz
  rw [Real.norm_eq_abs,abs_of_nonneg hz.1]
  exact hz.2

theorem reached_mean (h : G.bounded B) (hf : G.active.Finite) (hν : G.ν = 0)
    (hr : G.Legal G.optimal) (i : ℕ) :
    (∫ z, elapsed (G.play G.optimal z) ∂uniform.prod G.sample) ≤
      ∫ z, ind ((z.2.1 i).1 ≤ elapsed (G.play G.optimal z)) ∂uniform.prod G.sample := by
  have := sample_prob h
  have := clocks_prob h i
  let μ := uniform.prod G.sample
  let τ (z : ℝ × Sample) := elapsed (G.play G.optimal z)
  have he : Measurable τ := elapsed_meas hr
  let R (z : ℝ × Sample) := ind ((z.2.1 i).1 ≤ τ z)
  have hm : Measurable R := Measurable.ite (measurableSet_le
    ((measurable_pi_apply i).comp measurable_snd.fst).fst he) measurable_const measurable_const
  have hi : Integrable R μ := by
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun z => ?_)
    unfold R ind
    split <;> simp
  let F (z : (ℝ × Sample) × ℝ × ℝ) := ind (z.2.1 ≤ τ z.1)
  have hF : Integrable F (μ.prod (G.clocks i)) := by
    have hm' : Measurable F := Measurable.ite
      (measurableSet_le measurable_snd.fst (he.comp measurable_fst)) measurable_const measurable_const
    refine (integrable_const (1:ℝ)).mono' hm'.aestronglyMeasurable (.of_forall fun z => ?_)
    unfold F ind
    split <;> simp
  have hrefresh := (refresh_map h i).comp (Slots.swap_mp G.sample (G.clocks i))
  have hp := ((MeasurePreserving.id uniform).prod hrefresh).comp
    (measurePreserving_prodAssoc uniform G.sample (G.clocks i))
  calc
    _ = ∫ z, F z ∂μ.prod (G.clocks i) := by
      rw [integral_prod F hF]
      apply integral_congr_ae
      filter_upwards [elapsed_range h G.optimal] with z hz
      have ht : τ z ∈ Icc 0 1 := hz
      change τ z = ∫ p, (Iic (τ z)).indicator (fun _ => (1:ℝ)) p.1 ∂G.clocks i
      rw [integral_pull (clock_fst h i) (measurable_const.indicator measurableSet_Iic),
        integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,mul_one,
        uniform,measureReal_restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,
        min_eq_right ht.2,Real.volume_real_Ioc_of_le ht.1,sub_zero]
    _ ≤ _ := by
      change _ ≤ ∫ z, R z ∂uniform.prod G.sample
      rw [← integral_pull hp hm]
      refine integral_mono_ae hF (hp.integrable_comp_of_integrable hi) ?_
      have hw := (measurePreserving_snd (μ:=uniform) (ν:=G.sample)).comp
        (measurePreserving_fst (ν:=G.clocks i))
      filter_upwards [hw.quasiMeasurePreserving.ae (times_distinct h),
        hw.quasiMeasurePreserving.ae (Late.finite_events h hf hν)] with z htime hfin
      change F z ≤ R (z.1.1,refresh i z.2 z.1.2)
      unfold F R ind
      by_cases hl : z.2.1 ≤ τ z.1
      · have hv := virtual h hfin htime i z.2 z.1.1 hl
        have hn : ((refresh i z.2 z.1.2).1 i).1 ≤ τ (z.1.1,refresh i z.2 z.1.2) := by
          simpa only [τ,Function.comp_apply,refresh,Function.update_self] using hv
        rw [ite_eq_left hl,ite_eq_left hn]
      · rw [ite_eq_right hl]
        split <;> simp


end Sharp.PS.Clip
