module

public import ProphetSecretary.Proofs.Games.FirstStreamMecke
public import ProphetSecretary.Proofs.Games.FirstReach
import Mathlib.Tactic.Ring

/-! The stream term in ps/cap.tex, Lemma lem:first. On a sample with
distinct times only the selected point can contribute to the Mecke sum. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Sharp.Cloud

namespace Sharp.PS.First
open Game Cloud Next

namespace Stream

variable {G : Game} {B d : ℝ}

def excess (d : ℝ) (a : Event) :=
  if source a = 0 ∧ 0 < amount a then amount a-d else 0

theorem excess_meas (d : ℝ) : Measurable (excess d) :=
  Measurable.ite ((measurable_snd.fst (measurableSet_singleton 0)).inter
    (measurableSet_lt measurable_const measurable_snd.snd))
      (measurable_snd.snd.sub measurable_const) measurable_const

theorem total_eq (hd : 0 ≤ d) (w : Sample) (v : Draw) (he : G.events w = offers G v)
    (hf : {e ∈ G.events w | 0 < amount e}.Finite)
    (hi : (G.events w).InjOn Prod.fst) (hv : Function.Injective v.2.2) :
    ENNReal.ofReal (excess d (G.play firstPositive (0,w))) = total G d v := by
  let a := G.play firstPositive (0,w)
  have miss (i : ℕ) (hi' : i ∈ Finset.range v.2.1)
      (hne : 0 < (v.2.2 i).2 → a ≠ point 0 (v.2.2 i)) :
      term d (offers G v) (v.2.2 i) = 0 := by
    have hm : point 0 (v.2.2 i) ∈ G.events w := by
      rw [he]
      exact Or.inr ⟨_,⟨i,Finset.mem_range.mp hi',rfl⟩,rfl⟩
    rw [← he,term]
    split_ifs with hr
    · by_cases hp : 0 < (v.2.2 i).2
      · exact (hne hp (play_eq G (0,w) hi hm hp hr)).elim
      exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr ((le_of_not_gt hp).trans hd))
    · rfl
  change ENNReal.ofReal (excess d a) = _
  unfold excess total
  split_ifs with ha
  · have hfirst : firstIn {e ∈ G.events w | 0 < amount e} a := by
      rcases play_cases G (0,w) hf hi with ⟨_,hx⟩|hx
      · have : a = expiry := hx
        exact (ha.2.ne (congrArg amount this).symm).elim
      · exact hx
    have hm : a ∈ offers G v := he ▸ hfirst.1.1
    rcases (show a ∈ offers G v from hm) with ⟨i,_,hai⟩|⟨_,⟨i,hi',rfl⟩,hai⟩
    · exact (Nat.succ_ne_zero i ((congrArg source hai).trans ha.1)).elim
    have ha' : a = point 0 (v.2.2 i) := hai.symm
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi')]
    · rw [term,ite_eq_left ?_,ha']
      · rfl
      · intro b hb hp
        rw [← he] at hb
        have ht := hfirst.2 b ⟨hb,hp⟩
        rw [ha'] at ht
        exact ht
    · intro j hj hji
      apply miss j hj
      intro _ hj'
      have eq := hj'.symm.trans ha'
      exact hji (hv (Prod.ext (congrArg (fun e : Event => e.1) eq) (congrArg amount eq)))
  · rw [ENNReal.ofReal_zero]
    refine (Finset.sum_eq_zero fun i hi' => miss i hi' ?_).symm
    intro hp heq
    exact ha ⟨congrArg source heq,by rw [heq]; exact hp⟩

theorem excess_integral (h : G.bounded B) (hf : G.finiteCount) [IsFiniteMeasure G.ν]
    (hd : 0 ≤ d) (hν : ∀ᵐ y ∂G.ν, d ≤ y) :
    (∫ z, excess d (G.play firstPositive z) ∂uniform.prod G.sample) =
      (∫ t, G.sample.real (reach G t) ∂uniform) * ∫ y, y-d ∂G.ν := by
  have := sample_prob h
  have := clocks_prob h
  obtain ⟨ρ,hρ,h₁,h₂,he⟩ := law_coupling h (measure_lt_top _ _)
  let g (w : Sample) := excess d (G.play firstPositive (0,w))
  have hm : Measurable g := (excess_meas d).comp
    ((legal_firstPositive h hf).1.comp (measurable_const.prodMk measurable_id))
  have hp : 0 ≤ᵐ[G.sample] g := by
    filter_upwards [stream_ae h hν] with w hw
    change 0 ≤ excess d (G.play firstPositive (0,w))
    unfold excess
    split_ifs with ha
    · apply sub_nonneg.mpr
      rcases G.play_mem_or_expiry firstPositive (0,w) with (⟨i,hi,he⟩|⟨p,hp,he⟩)|he
      · exact (Nat.succ_ne_zero i ((congrArg source he).trans ha.1)).elim
      · rw [← he]
        exact hw p hp
      · rw [he] at ha
        exact (lt_irrefl (0:ℝ) ha.2).elim
    · exact le_rfl
  have hv : ∀ᵐ v ∂Next.law G, Function.Injective v.2.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae (batch_injective G.ν)
  have ht : (∫⁻ w, ENNReal.ofReal (g w) ∂G.sample) =
      ∫⁻ w, total G d w ∂Next.law G := by
    rw [← h₁.lintegral_comp hm.ennreal_ofReal,← h₂.lintegral_comp (total_meas G d)]
    apply lintegral_congr_ae
    filter_upwards [he,h₁.quasiMeasurePreserving.ae (finite_above h le_rfl hf),
      h₁.quasiMeasurePreserving.ae (times_distinct h),h₂.quasiMeasurePreserving.ae hv]
      with z hz hfin hi hinj
    exact total_eq hd _ _ hz hfin hi hinj
  have hr : Measurable (fun t => G.sample.real (reach G t)) :=
    (reach_mass_meas G).ennreal_toReal
  have hy : Measurable (fun y : ℝ => y-d) := measurable_id.sub measurable_const
  change (∫ z, g z.2 ∂uniform.prod G.sample) = _
  rw [integral_pull measurePreserving_snd hm,integral_eq_lintegral_of_nonneg_ae hp
    hm.aestronglyMeasurable,ht,total_factor h,ENNReal.toReal_mul,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => measureReal_nonneg)
      hr.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (hν.mono fun _ hy => sub_nonneg.mpr hy)
      hy.aestronglyMeasurable]
  simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Stream

theorem stream_excess {E : Normal} {S : Set ℕ} {s : ℝ} (h : E.G.finiteUnit)
    (hS : S ⊆ E.G.active) (hs : s ∈ Ioc 0 1) (hd : 0 ≤ E.d)
    (hν : ∀ᵐ y ∂E.G.ν, E.d ≤ y)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) :
    let F := E.G.subset S s
    let a := fun z => F.play firstPositive z
    (∫ z, if source (a z) = 0 ∧ 0 < amount (a z) then amount (a z)-E.d else 0
      ∂uniform.prod F.sample) =
      (E.generating S s 1)⁻¹ * (∫ y, y-E.d ∂E.G.ν)*s*
        (∫ z in (0:ℝ)..1, E.generating S s z) := by
  intro F a
  obtain ⟨B,hB⟩ := h.1.1
  have hs' := Ioc_subset_Icc_self hs
  have := subset_finite h S s
  have hf : F.finiteCount := (E.G.intensity_subset S hs' _).trans_lt h.2.2
  have hν' : ∀ᵐ y ∂F.ν, E.d ≤ y := Measure.ae_smul_measure hν _
  have ht : (∫ t, F.sample.real (reach F t) ∂uniform) =
      (E.generating S s 1)⁻¹ * ∫ z in (0:ℝ)..1, E.generating S s z := by
    have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t => F.sample.real (reach F t)) 1
    rw [sub_self,sub_zero] at he
    rw [uniform,← intervalIntegral.integral_of_le zero_le_one,← he,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    exact fun _ hz => reach_prob h hS hs hl hz
  have hy : (∫ y, y-E.d ∂F.ν) = s * ∫ y, y-E.d ∂E.G.ν := by
    change (∫ y, y-E.d ∂ENNReal.ofReal s • E.G.ν) = _
    rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hs.1.le]
  refine (Stream.excess_integral (bounded_subset hB S hs') hf hd hν').trans ?_
  rw [ht,hy]
  ring

end Sharp.PS.First
