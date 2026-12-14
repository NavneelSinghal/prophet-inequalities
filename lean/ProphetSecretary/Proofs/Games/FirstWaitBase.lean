module

public import ProphetSecretary.Proofs.Games.ClipReach
public import ProphetSecretary.Proofs.Games.Early
public import ProphetSecretary.Proofs.Games.LocalFiniteness
public import ProphetSecretary.Trials
import Mathlib.MeasureTheory.Integral.Layercake

/-! The first positive offer, including the case of no positive offers,
and its elapsed time in terms of survival probabilities. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.First
open Game

variable {G : Game} {B : ℝ}

theorem play_cases (G : Game) (z : ℝ × Sample)
    (hf : {e ∈ G.events z.2 | 0 < amount e}.Finite)
    (hi : (G.events z.2).InjOn Prod.fst) :
    ({e ∈ G.events z.2 | 0 < amount e} = ∅ ∧ G.play firstPositive z = expiry) ∨
      firstIn {e ∈ G.events z.2 | 0 < amount e} (G.play firstPositive z) :=
  Late.first_cases hf (hi.mono fun _ he => he.1)

theorem play_eq (G : Game) (z : ℝ × Sample)
    (hi : (G.events z.2).InjOn Prod.fst) {e : Event}
    (he : e ∈ G.events z.2) (hp : 0 < amount e)
    (ht : ∀ a ∈ G.events z.2, 0 < amount a → e.1 ≤ a.1) :
    G.play firstPositive z = e :=
  Slots.first_eq_of_inj (hi.mono (show {a ∈ G.events z.2 | 0 < amount a} ⊆ _ from
    fun _ ha => ha.1)) ⟨⟨he,hp⟩,fun a ha => ht a ha.1 ha.2⟩

theorem reached_iff (G : Game) (z : ℝ × Sample)
    (hf : {e ∈ G.events z.2 | 0 < amount e}.Finite)
    (hi : (G.events z.2).InjOn Prod.fst) {t : ℝ} (ht : t ≤ 1) :
    t ≤ elapsed (G.play firstPositive z) ↔
      ∀ e ∈ G.events z.2, 0 < amount e → t ≤ e.1 := by
  rcases play_cases G z hf hi with ⟨hn,he⟩|he
  · constructor
    · intro _ e hem hp
      have hm : e ∈ {e ∈ G.events z.2 | 0 < amount e} := ⟨hem,hp⟩
      rw [hn] at hm
      contradiction
    · intro _
      rw [he]
      simpa [elapsed,expiry] using ht
  · exact ⟨fun h e hem hp => (h.trans (min_le_right _ _)).trans (he.2 e ⟨hem,hp⟩),
      fun h => le_min ht (h _ he.1.1 he.1.2)⟩

theorem times_lt_one (h : G.bounded B) :
    ∀ᵐ w ∂G.sample, ∀ e ∈ G.events w, e.1 < 1 := by
  have hn : ∀ᵐ w ∂G.sample, ∀ i, (readEvent w i).1 ≠ 1 := by
    refine ae_all_iff.mpr fun i => ?_
    have hp : MeasurePreserving (fun w => (readEvent w i).1) G.sample uniform := by
      have := clocks_prob h
      have := batches_prob h
      rcases i with i|⟨k,j⟩
      · exact (clock_fst h i).comp ((measurePreserving_eval_infinitePi G.clocks i).comp
          (measurePreserving_fst (ν := Measure.infinitePi G.batches)))
      · exact (batch_time h k j).comp (batch_marginal h k)
    exact hp.quasiMeasurePreserving.ae (show ∀ᵐ t ∂uniform, t ≠ 1 by rw [ae_iff]; simp [uniform])
  filter_upwards [times_ae h,hn] with w ht hw e he
  refine lt_of_le_of_ne (ht e he).2 ?_
  obtain ⟨i,_,rfl⟩ := mem_events.mp he
  exact hw i

theorem play_expiry_iff (h : G.bounded B) (hf : G.finiteCount) :
    ∀ᵐ z ∂uniform.prod G.sample, G.play firstPositive z = expiry ↔
      ∀ e ∈ G.events z.2, 0 < amount e → 1 ≤ e.1 := by
  have := sample_prob h
  have hp := (measurePreserving_snd (μ := uniform) (ν := G.sample)).quasiMeasurePreserving
  filter_upwards [hp.ae (finite_above h le_rfl hf),hp.ae (times_distinct h),
    hp.ae (times_lt_one h)] with z hz hi ht
  rw [← reached_iff G z hz hi le_rfl]
  constructor
  · intro he
    simp [he,elapsed,expiry]
  · intro he
    exact (G.play_mem_or_expiry _ z).resolve_left fun hem =>
      (ht _ hem).not_ge (he.trans (min_le_right _ _))

theorem elapsed_survival (h : G.bounded B) (hf : G.finiteCount) :
    (∫ z, elapsed (G.play firstPositive z) ∂uniform.prod G.sample) =
      ∫ y in (0:ℝ)..1, (uniform.prod G.sample).real
        {z | 1-y ≤ elapsed (G.play firstPositive z)} := by
  have hτ := Clip.elapsed_range h firstPositive
  have hi := Clip.elapsed_int h (legal_firstPositive h hf)
  rw [hi.integral_eq_integral_Ioc_meas_le (hτ.mono fun _ hz => hz.1) (hτ.mono fun _ hz => hz.2)]
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t => (uniform.prod G.sample).real {z | t ≤ elapsed (G.play firstPositive z)}) 1
  rw [sub_self,sub_zero,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one] at he
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact he.symm

end Sharp.PS.First
