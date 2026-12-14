module

public import ProphetSecretary.Proofs.FO.SmoothingLaw
public import ProphetSecretary.FreeOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Free-order.tex lines 663–679. The uniform error is ε/2. For the
replacement term we keep the finite mean of the exponential law symbolic,
since the only needed limit multiplies it by ε. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology ENNReal

namespace Sharp.FO.Finish
variable {n : ℕ} {X Y : Family n}

open IID.Finite
variable {μ : Law} {ε : ℝ}

theorem noise_mean (he : 0 < ε) : (∫ x, x ∂noise ε) = ε/2 := by
  rw [noise,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr he.le),
    ← intervalIntegral.integral_of_le he.le,integral_id]
  field_simp
  ring

theorem perturb_step (hμ : Offer μ) (he : 0 < ε) (b : ℝ) :
    |step (perturb μ ε) b - step μ b| ≤ ε/2 := by
  have := noise_prob he
  have := hμ.1
  have hm : Measurable (fun z : ℝ × ℝ => z.1+z.2) := measurable_fst.add measurable_snd
  have h1 : Integrable (fun z : ℝ × ℝ => max (z.1+z.2) b) (μ.prod (noise ε)) :=
    (integrable_map_measure (measurable_id.max measurable_const).aestronglyMeasurable
      hm.aemeasurable).mp (step_integrable (perturb_offer hμ he) b)
  have h2 := (step_integrable hμ b).comp_fst (noise ε)
  have h3 := (noise_int he).comp_snd μ
  have h4 : step μ b = ∫ z : ℝ × ℝ, max z.1 b ∂μ.prod (noise ε) := by
    rw [integral_fun_fst (fun x => max x b), probReal_univ, one_smul]
    rfl
  have h5 : ε/2 = ∫ z : ℝ × ℝ, z.2 ∂μ.prod (noise ε) := by
    rw [integral_fun_snd (fun x => x), probReal_univ, one_smul,noise_mean he]
  rw [h4,h5,step,perturb,integral_map hm.aemeasurable
    (step_integrable (perturb_offer hμ he) b).aestronglyMeasurable]
  change |(∫ z, max (z.1+z.2) b ∂μ.prod (noise ε)) - _| ≤ _
  rw [← integral_sub h1 h2]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae (h1.sub h2).abs h3 ?_)
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae (noise_support ε)] with z hz
  exact (abs_max_sub_max_le_abs _ _ _).trans_eq
    (by rw [add_sub_cancel_left, abs_of_nonneg hz.1.le])

theorem step_distance_zero (hμ : Offer μ) (b : ℝ) :
    |step μ b - max 0 b| ≤ step μ 0 := by
  have := hμ.1
  have hs : max 0 b = ∫ _x, max 0 b ∂μ := by simp
  rw [step,hs,← integral_sub (step_integrable hμ b) (integrable_const _)]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    ((step_integrable hμ b).sub (integrable_const _)).abs (step_integrable hμ 0) ?_)
  filter_upwards [hμ.2.1] with x hx
  exact (abs_max_sub_max_le_abs _ _ _).trans_eq
    (by rw [sub_zero, abs_of_nonneg hx, max_eq_left hx])

def errorScale (μ : Law) := 1/2 + (step fresh 0 + step μ 0)

theorem smooth_step (hμ : Offer μ) (he : ε ∈ Ioo 0 1) (b : ℝ) :
    |step (smooth μ ε) b - step μ b| ≤ ε * errorScale μ := by
  have h1 := step_integrable (perturb_offer hμ he.1) b
  have h2 := step_integrable fresh_offer b
  have he' : step (smooth μ ε) b =
      (1-ε)*step (perturb μ ε) b + ε*step fresh b := by
    rw [step,smooth,integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
      (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr he.2.le), ENNReal.toReal_ofReal he.1.le,
      smul_eq_mul,smul_eq_mul]
    rfl
  have hr : |step fresh b - step μ b| ≤ step fresh 0 + step μ 0 := by
    refine (abs_sub_le _ (max 0 b) _).trans (add_le_add (step_distance_zero fresh_offer b) ?_)
    rw [abs_sub_comm]
    exact step_distance_zero hμ b
  rw [he', show (1-ε)*step (perturb μ ε) b + ε*step fresh b - step μ b =
      (1-ε)*(step (perturb μ ε) b - step μ b) + ε*(step fresh b - step μ b) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr he.2.le),abs_of_nonneg he.1.le,
      errorScale,mul_add,show ε*(1/2) = ε/2 by ring]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ he.1.le)).trans
    (perturb_step hμ he.1 b)) (mul_le_mul_of_nonneg_left hr he.1.le)

/-- Transfer any nonnegative factor from regular independent offers to all
integrable nonnegative independent offers, for two or more labels. -/
theorem remove_density (hX : Valid X) (hn : 2 ≤ n) {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ Y : Family n, Regular Y → g ≤ freeOrder Y / prophet Y) :
    g ≤ freeOrder X / prophet X := by
  let D := fun ε : ℝ => ∑ i, ε * errorScale (X i)
  have hd : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous D := continuous_finsetSum _ fun _ _ => continuous_id.mul continuous_const
    simpa [D] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [le_div_iff₀ hX.2.2]
  have hu : Tendsto (fun ε => freeOrder X + D ε) (𝓝[>] (0:ℝ)) (𝓝 (freeOrder X)) := by
    simpa only [add_zero] using hd.const_add (freeOrder X)
  have hl : Tendsto (fun ε => g*(prophet X - D ε)) (𝓝[>] (0:ℝ)) (𝓝 (g*prophet X)) := by
    simpa only [sub_zero] using (hd.const_sub (prophet X)).const_mul g
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one),
    hd.eventually (gt_mem_nhds hX.2.2)] with ε he hsmall
  let Y : Family n := fun i => smooth (X i) ε
  have hY (i : Fin n) : Offer (Y i) := smooth_offer (hX.2.1 i) he
  have hi (i : Fin n) := smooth_step (hX.2.1 i) he
  have hp : prophet X - D ε ≤ prophet Y := by
    apply sub_le_iff_le_add.mpr
    exact benchmark_close hX.2.1 hY (e := fun i => ε*errorScale (X i))
      (fun i b => by rw [abs_sub_comm]; exact hi i b) 0
  have hp' : 0 < prophet Y := (sub_pos.mpr hsmall).trans_le hp
  have hr : Regular Y := ⟨hn,⟨hX.1,hY,hp'⟩,fun i => smooth_density (hX.2.1 i) he⟩
  exact (mul_le_mul_of_nonneg_left hp hg).trans (((le_div_iff₀ hp').mp (h Y hr)).trans
    (freeOrder_close hY hX.2.1 hi))

theorem singleton (X : Family 1) (hX : Valid X) : freeOrder X = prophet X := by
  have hs : ∀ i, IsProbabilityMeasure (X i) := fun i => (hX.2.1 i).1
  have hv (σ : Order 1) : continuation X σ 0 = step (X 0) 0 := by
    have he := continuation_step X σ (0 : Fin 1)
    rw [Subsingleton.elim (σ 0) (0 : Fin 1)] at he
    simpa using he
  have hp : prophet X = step (X 0) 0 := by
    change (∫ x, top 0 x ∂Measure.pi X) = _
    rw [top_integral (n := 0) hX.2.1]
    simp [top_zero, step]
  rw [freeOrder_eq hX.2.1,hp]
  simp [hv]

theorem general_lower (hX : Valid X) (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034)
    (h : ∀ Y : Family n, Regular Y → root + 3/(10^8 * (n:ℝ)) ≤ freeOrder Y / prophet Y) :
    root + 3/(10^8 * (n:ℝ)) ≤ freeOrder X / prophet X := by
  rcases (show 1 ≤ n from hX.1).eq_or_lt with h1 | hn
  · subst n
    rw [singleton X hX,div_self hX.2.2.ne']
    norm_num
    linarith [hg.2]
  · exact remove_density hX hn (add_nonneg (by linarith [hg.1])
      (div_nonneg (by norm_num) (by positivity))) h

end Sharp.FO.Finish
