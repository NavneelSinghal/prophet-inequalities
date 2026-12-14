module

public import ProphetSecretary.Proofs.Prices.MovementDuration
public import ProphetSecretary.Proofs.Games.FirstWait
public import ProphetSecretary.Proofs.Games.Dilation
public import ProphetSecretary.Proofs.Games.RejectZero

/-! The first positive offer provides a lower bound for the elapsed
time of any policy rejecting zero. When there is no stream, its survival
probability is the product over the remaining labelled offers. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Movement
open Game PS

variable {G : Game} {S : Finset ℕ} {B : ℝ}

/-- Once a policy rejects zeros it cannot stop before the first positive rule. -/
theorem first_elapsed_le (h : G.bounded B) (hf : G.finiteCount) {r : Policy} (hr : G.Legal r)
    (hp : ∀ᵐ z ∂uniform.prod G.sample, G.play r z = expiry ∨ 0 < amount (G.play r z)) :
    (∫ z, elapsed (G.play firstPositive z) ∂uniform.prod G.sample) ≤
      ∫ z, elapsed (G.play r z) ∂uniform.prod G.sample := by
  have := sample_prob h
  have qm := (measurePreserving_snd (μ := uniform) (ν := G.sample)).quasiMeasurePreserving
  refine integral_mono_ae (Clip.elapsed_int h (legal_firstPositive h hf)) (Clip.elapsed_int h hr) ?_
  filter_upwards [hp,qm.ae (finite_above h le_rfl hf),qm.ae (times_distinct h)] with z hz hfin hi
  have h₁ : elapsed (G.play firstPositive z) ≤ 1 := min_le_left _ _
  rcases hz with he|hn
  · simp [he,elapsed,expiry]
  · rcases G.play_mem_or_expiry r z with he|he
    · exact le_min h₁ ((First.reached_iff G z hfin hi h₁).mp le_rfl _ he hn)
    · simp [he,elapsed,expiry]

theorem elapsed_eq_duration_closed (h : G.finiteUnit) (hν : G.ν = 0)
    (hS : (S : Set ℕ) ⊆ G.active) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    let F := G.subset S s
    (∫ z, elapsed (F.play firstPositive z) ∂uniform.prod F.sample) = duration G S := by
  obtain ⟨B,hB⟩ := h.1.1
  let F := G.subset S s
  have hF := bounded_subset hB S hs
  have hf : F.finiteCount := (G.intensity_subset S hs _).trans_lt h.2.2
  have hν' : F.ν = 0 := by simp [F,Game.subset,hν]
  have : IsFiniteMeasure F.ν := by rw [hν']; infer_instance
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (surv G S) 1
  rw [sub_self,sub_zero] at he
  refine (First.elapsed_reach hF hf).trans (Eq.trans ?_ he)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro y hy
  have H := First.reach_law (G := F) hF
    (show 1-y ∈ Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩)
  rw [hν'] at H
  refine H.trans ?_
  simp only [Measure.real,FunLike.coe_zero,Pi.zero_apply,ENNReal.toReal_zero,mul_zero,
    neg_zero,exp_zero,mul_one]
  have ha : F.active = (S : Set ℕ) := inter_eq_self_of_subset_right hS
  rw [ha]
  exact S.tprod_subtype (fun j => 1-(1-y)*success G j)

theorem elapsed_eq_duration (h : G.finiteUnit) (hν : G.ν = 0)
    (hS : (S : Set ℕ) ⊆ G.active) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    let F := G.subset S s
    (∫ z, elapsed (F.play firstPositive z) ∂uniform.prod F.sample) = duration G S :=
  elapsed_eq_duration_closed h hν hS (Ioc_subset_Icc_self hs)

/-- With both streams zero, the dilation comparison can also be used
at the endpoints, with thinning parameter one. -/
theorem slope_closed (h : G.finiteUnit) (hν : G.ν = 0) (hS : (S : Set ℕ) ⊆ G.active)
    {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc s 1) :
    duration G S * (t-s) ≤ G.v S t-G.v S s := by
  obtain ⟨B,hB⟩ := h.1.1
  let F := G.subset S s
  have hF := bounded_subset hB S hs
  have hT := bounded_subset hB S (show t ∈ Icc (0:ℝ) 1 from ⟨hs.1.trans ht.1,ht.2⟩)
  have hf : F.finiteCount := (G.intensity_subset S hs _).trans_lt h.2.2
  rw [le_sub_comm]
  change F.V ≤ _
  refine csSup_le ⟨_,wait,F.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  obtain ⟨r',hr',hv,hp⟩ := reject_zero hF h.1.2.1 hr
  have he := first_elapsed_le hF hf hr' hp
  rw [elapsed_eq_duration_closed h hν hS hs] at he
  have H := Thin.compare hT hF rfl rfl (right_mem_Icc.mpr zero_le_one)
    (by simp [Game.subset,hν]) rfl hr'
  rw [show (G.subset S t).J - (G.subset S s).J = t-s by simp [Game.subset,h.2.1]] at H
  rw [le_sub_iff_add_le,mul_comm (duration G S)]
  exact (add_le_add hv (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht.1))).trans H

theorem slope (h : G.finiteUnit) (hν : G.ν = 0) (hS : (S : Set ℕ) ⊆ G.active)
    {s t : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc s 1) :
    duration G S * (t-s) ≤ G.v S t-G.v S s :=
  slope_closed h hν hS (Ioc_subset_Icc_self hs) (Ioc_subset_Icc_self ht)

end Sharp.Prices.Movement
