module

public import ProphetSecretary.Proofs.Games.PrizeReversePolicy
public import ProphetSecretary.Proofs.Games.SlotsTransfer
public import ProphetSecretary.Proofs.Games.LocalFiniteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter ProbabilityTheory
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Game.Prize
open PS.Slots
variable {G : Game} {B H J : ℝ} {ν : Law}

/-! Reverse rare-prize comparison. The error from replacing the running
reward by a Poisson prize vanishes uniformly for 0 ≤ J ≤ 1 and fixed B. -/

theorem reverse_step (hp : 0 < H) (hJ : J ∈ Icc 0 1)
    {t x : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 B) :
    x + J*t - (B+1)/H ≤ x + (H-x)*(1-exp (-(t*(J/H)))) := by
  have htj := mul_nonneg hJ.1 ht.1
  have htj' : J*t ≤ 1 := (mul_le_of_le_one_right hJ.1 ht.2).trans hJ.2
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(J*t/H))) (add_nonneg htj hx.1)
  have hc : J*t/H*(J*t+x) ≤ (B+1)/H := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hp.le
    exact (mul_le_of_le_one_left (add_nonneg htj hx.1) htj').trans (by linarith [hx.2])
  rw [show t*(J/H) = J*t/H by ring]
  exact le_trans (by linarith only [he,hc]) (prophet_step (J*t) hp x)

/-- A rule for the game with running reward can be run in the game
with prizes, taking the first large prize if it arrives before the
rule stops. No finiteness of the original stream or labels is needed. -/
theorem online_lower (h : G.bounded B) (h0 : G.J = 0) (hb0 : G.bonus = 0)
    (hJ : J ∈ Icc 0 1) (hBH : B < H) :
    ({G with J := J} : Game).V ≤ (G.addStream (marks J H)).V + (B+1)/H := by
  let ν := marks J H
  let L := G.addStream ν
  let R : Game := {G with J := J}
  have hp := h.1.trans_lt hBH
  have hν : positiveMarks ν H := marks_pos J hp
  have hn : ∀ᵐ x ∂ν, x = H :=
    Measure.ae_smul_measure (by simp : ∀ᵐ x ∂Measure.dirac H, x = H) _
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  have := sample_prob h
  have hw := widen h hBH.le
  have hadd := bounded_addStream hw hν
  have hR : R.bounded B := ⟨h.1,hJ.1,h.2.2⟩
  obtain ⟨μ,hm,ha,hb,he⟩ := superpose hw hν.1 (hν.2.mono fun _ hx => hx.1.le) hadd
  refine csSup_le ⟨_,wait,R.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  have hg : G.Legal r := hr
  have hL : L.Legal (intercept H r) :=
    intercept_legal (F := G) hadd hp rfl hg
  let a := fun z => amount (G.play r z)
  let t := fun z => elapsed (G.play r z)
  let F := gain H a a t
  have hta : Measurable t := measurable_const.min hg.1.fst
  have hma : Measurable a := hg.1.snd.snd
  have hia : Integrable a (uniform.prod G.sample) := by
    simpa only [score,h0,hb0,zero_mul,add_zero] using integrable_score h hg
  have hF : Measurable F := gain_meas H hma hma hta
  have hi : Integrable F ((uniform.prod G.sample).prod (batchLaw ν)) :=
    gain_int H hia hia hta
  have hva := (MeasurePreserving.id uniform).prod ha
  have hvb := ((measurePreserving_prodAssoc uniform G.sample (batchLaw ν)).symm _).comp
    ((MeasurePreserving.id uniform).prod hb)
  have hlo := amounts_ae h (p:=fun x => 0 ≤ x) le_rfl (fun i hi => (h.2.2.1 i hi).1.2.1)
    (h.2.2.2.1.mono fun _ hx => hx.1)
  have hh := measurePreserving_fst.comp hb
  have mp := measurePreserving_snd (μ := uniform) (ν := μ)
  rw [← sub_le_iff_le_add]
  refine le_trans ?_ (value_le_V hadd hL)
  calc
    _ ≤ ∫ z, F z ∂(uniform.prod G.sample).prod (batchLaw ν) := by
      change (∫ z, R.score (R.play r z) ∂uniform.prod G.sample) - _ ≤ _
      have hsz : Integrable (fun z => R.score (R.play r z)) (uniform.prod G.sample) :=
        integrable_score hR hr
      have heq : (∫ _ : ℝ × Sample, (B+1)/H ∂uniform.prod G.sample) = (B+1)/H := by
        rw [integral_const,probReal_univ,one_smul]
      rw [← heq,← integral_sub hsz (integrable_const _),integral_prod F hi]
      refine integral_mono_ae (hsz.sub (integrable_const _)) hi.integral_prod_left ?_
      have hs := (measurePreserving_snd (μ:=uniform) (ν:=G.sample)).quasiMeasurePreserving
      filter_upwards [hs.ae (times_ae h),hs.ae (amounts_bounded h),hs.ae hlo] with z hz hu hl
      have hz' : t z ∈ Icc 0 1 ∧ a z ∈ Icc 0 B := by
        rcases G.play_mem_or_expiry r z with hh|hh
        · exact ⟨⟨le_min zero_le_one (hz _ hh).1.le,min_le_left _ _⟩,hl _ hh,hu _ hh⟩
        · norm_num [t,a,elapsed,amount,hh,expiry,h.1]
      dsimp only [F]
      rw [gain_mean (w:=z) (t:=t) hz'.1,show ν.real univ = J/H from marks_total hJ.1 hp]
      change a z + J*t z + G.bonus * _ - _ ≤ _
      rw [hb0,zero_mul,add_zero]
      exact reverse_step hp hJ hz'.1 hz'.2
    _ = _ := by
      change _ = ∫ z, L.score (L.play (intercept H r) z) ∂uniform.prod L.sample
      rw [← integral_pull hvb hF,← integral_pull hva (g:=fun z => L.score (L.play (intercept H r) z))
        (L.measurable_score.comp hL.1)]
      apply integral_congr_ae
      filter_upwards [mp.quasiMeasurePreserving.ae he,
        (ha.comp mp).quasiMeasurePreserving.ae (times_distinct hadd),
        (ha.comp mp).quasiMeasurePreserving.ae (times_ae hadd),
        (hh.comp mp).quasiMeasurePreserving.ae (amounts_bounded h),
        (hh.comp mp).quasiMeasurePreserving.ae (times_ae h),
        ((measurePreserving_snd.comp hb).comp mp).quasiMeasurePreserving.ae (cloud_ae hn)]
        with z hz hu ht hhi ht' hc
      change a (z.1,(jointBase z.2).1) + (H-a (z.1,(jointBase z.2).1)) *
        hit (t (z.1,(jointBase z.2).1)) (jointBase z.2).2 =
          L.score (L.play (intercept H r) (z.1,jointAdded z.2))
      have he' : L.events (jointAdded z.2) = G.events (jointBase z.2).1 ∪
          pointsOf (jointBase z.2).2 := hz
      have hus : (L.events (jointAdded z.2)).InjOn Prod.fst := hu
      rw [he'] at hus
      have htime : ∀ e ∈ pointsOf (jointBase z.2).2, e.1 ≤ 1 :=
        fun e he => (ht e (show e ∈ L.events (jointAdded z.2) from by rw [he']; exact Or.inr he)).2
      simp only [score,show L.J = 0 from h0,show L.bonus = 0 from hb0,zero_mul,add_zero,
        a,t,play,he']
      exact (intercept_payment r z.1 ht' htime (fun e he => (hhi e he).trans_lt hBH) hc hus).symm

end Sharp.Game.Prize
