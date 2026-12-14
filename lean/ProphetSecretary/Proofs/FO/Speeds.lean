module

public import ProphetSecretary.Proofs.FO.SpeedsChoice
public import ProphetSecretary.Proofs.FO.SpeedsBounds
public import ProphetSecretary.Proofs.FO.ArrivalWinning

/-!
Lemma fp, free-order.tex lines 478–538. The paper uses weak convergence
of Stieltjes measures. Here a change of time gives the same continuity more
directly. A draw at speed a becomes a draw at speed b by multiplying by a/b.
This change also fixes the integration limits of the cumulative hazard inside
the load integral. Both applications of dominated convergence then involve
a single fixed probability measure or its restriction.
-/

@[expose] public section
noncomputable section

namespace Sharp.FO.Choice
open MeasureTheory Set Real Arrival
variable {n : ℕ} {X : Family n} {a b : Fin n → ℝ} {g : ℝ}

private def rescale (a b : Fin n → ℝ) (i : Fin n) (r : ℝ) := a i * r / b i

private lemma rescale_meas (a b : Fin n → ℝ) (i : Fin n) :
    Measurable (rescale a b i) :=
  (measurable_const.mul measurable_id).div_const _

private lemma rescale_mono (ha : Speeds a) (hb : Speeds b) (i : Fin n) :
    StrictMono (rescale a b i) :=
  fun _ _ h => div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h (ha.1 i)) (hb.1 i)

private lemma rescale_nonneg (ha : Speeds a) (hb : Speeds b) (i : Fin n)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ rescale a b i r :=
  div_nonneg (mul_nonneg (ha.1 i).le hr) (hb.1 i).le

private lemma rescale_mem (ha : Speeds a) (hb : Speeds b) (i : Fin n)
    {r : ℝ} (hr : r ∈ Icc 0 (1 / a i)) :
    rescale a b i r ∈ Icc 0 (1 / b i) :=
  ⟨rescale_nonneg ha hb i hr.1, (div_le_div_iff_of_pos_right (hb.1 i)).mpr
    ((le_div_iff₀' (ha.1 i)).mp hr.2)⟩

private lemma rescale_cont (a : Fin n → ℝ) (i : Fin n) (r : ℝ) :
    ContinuousOn (fun b => rescale a b i r) {b | Speeds b} :=
  continuousOn_const.div (continuous_apply i).continuousOn (fun _ hb => (hb.1 i).ne')

private lemma rescale_drop (hX : Regular X) (ha : Speeds a) (hb : Speeds b) (i : Fin n) :
    dropLaw X b i = (dropLaw X a i).map (rescale a b i) := by
  have := drop_prob hX ha i
  have := drop_prob hX hb i
  apply Measure.ext_of_Iic
  intro r
  have hp : rescale a b i ⁻¹' Iic r = Iic (b i * r / a i) := by
    ext x
    change a i * x / b i ≤ r ↔ x ≤ b i * r / a i
    rw [div_le_iff₀ (hb.1 i), le_div_iff₀' (ha.1 i), mul_comm r]
  rw [Measure.map_apply (rescale_meas ..) measurableSet_Iic, hp,
    ← measureReal_eq_measureReal_iff, drop_cdf hX hb, drop_cdf hX ha,
    mul_div_cancel₀ _ (ha.1 i).ne']

private lemma rescale_kernel (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a)
    (i : Fin n) {r : ℝ} (hr : 0 ≤ r) :
    ContinuousOn (fun b => kernelP g (T X b (rescale a b i r))) {b | Speeds b} := by
  have hc := T_comp (v := id) hX (fun j => (continuous_apply j).continuousOn)
    (rescale_cont a i r)
  exact continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul hc))
    (fun _ hb => (kernel_den_pos hg (T_le_one hX hb (rescale_nonneg ha hb i hr))).ne')

/-- Common dominated convergence argument for the inner and outer integrals. -/
private lemma rescale_integral (ha : Speeds a) (i : Fin n) (μ : Law) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ r ∂μ, r ∈ Icc 0 (1 / a i))
    (F : (Fin n → ℝ) → ℝ → ℝ) (B : ℝ)
    (hm : ∀ b, Speeds b → Measurable (F b))
    (hb : ∀ b, Speeds b → ∀ r ∈ Icc 0 (1 / b i), F b r ∈ Icc 0 B)
    (hc : ∀ r, 0 ≤ r → ContinuousOn (fun b => F b (rescale a b i r)) {b | Speeds b}) :
    ContinuousOn (fun b => ∫ r, F b (rescale a b i r) ∂μ) {b | Speeds b} := by
  apply continuousOn_of_dominated _ _ (integrable_const B)
  · exact hμ.mono fun r hr => hc r hr.1
  · exact fun b h => ((hm b h).comp (rescale_meas ..)).aestronglyMeasurable
  · intro b h
    filter_upwards [hμ] with r hr
    have hu := hb b h _ (rescale_mem ha h i hr)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hu.1] using hu.2

private lemma rescale_hazard (hX : Regular X) (hg : g ∈ Ioo 0 1) (ha : Speeds a)
    (i : Fin n) (r : ℝ) :
    ContinuousOn (fun b => hazard X g b i (rescale a b i r)) {b | Speeds b} := by
  have := drop_prob hX ha i
  have hT := fun b hb u hu => T_le_one (a := b) (r := u) hX hb hu
  let F := fun (b : Fin n → ℝ) u => kernelP g (T X b u) * (b i * u)
  apply (rescale_integral ha i ((dropLaw X a i).restrict (Icc 0 r))
    (ae_restrict_of_ae (drop_support hX ha i)) F (kernelP g 1)
    (fun b _ => hazard_meas hX g b i)
    (fun b hb _ hu => hazard_integrand hT hg hb i hu)
    (fun u hu => (rescale_kernel hX hg ha i hu).mul
      ((continuous_apply i).continuousOn.mul (rescale_cont a i u)))).congr
  intro b hb
  have hm := rescale_mono ha hb i
  have hp : rescale a b i ⁻¹' Icc 0 (rescale a b i r) = Icc 0 r := by
    ext u
    change (0 ≤ rescale a b i u ∧ rescale a b i u ≤ rescale a b i r) ↔ 0 ≤ u ∧ u ≤ r
    have he : rescale a b i 0 = 0 := by simp [rescale]
    rw [hm.le_iff_le, ← hm.le_iff_le (a := 0) (b := u), he]
  change hazard X g b i (rescale a b i r) = ∫ u in Icc 0 r, F b (rescale a b i u) ∂dropLaw X a i
  rw [hazard, rescale_drop hX ha hb i,
    setIntegral_map measurableSet_Icc (hazard_meas hX g b i).aestronglyMeasurable
      (rescale_meas ..).aemeasurable, hp]

theorem load_cont (hX : Regular X) (hg : g ∈ Ioo 0 1) (i : Fin n) :
    ContinuousOn (fun a => load X g a i) {a | Speeds a} := by
  intro a ha
  have := drop_prob hX ha i
  have hT := fun b hb u hu => T_le_one (a := b) (r := u) hX hb hu
  let F := fun (b : Fin n → ℝ) r => kernelP g (T X b r) * exp (-hazard X g b i r)
  have hc := rescale_integral ha i (dropLaw X a i) (drop_support hX ha i) F (kernelP g 1)
    (fun b hb => load_meas hT hX hg hb i)
    (fun _ hb _ hr => load_integrand hT hg hb i hr.1)
    (fun r hr => (rescale_kernel hX hg ha i hr).mul (rescale_hazard hX hg ha i r).neg.rexp)
  have he : EqOn (fun b => load X g b i)
      (fun b => ∫ r, F b (rescale a b i r) ∂dropLaw X a i) {b | Speeds b} := by
    intro b hb
    change load X g b i = ∫ r, F b (rescale a b i r) ∂dropLaw X a i
    rw [load, rescale_drop hX ha hb i, integral_map (rescale_meas ..).aemeasurable
      (load_meas hT hX hg hb i).aestronglyMeasurable]
  exact hc.congr he a ha

/-- free-order.tex:478, Lemma fp. -/
theorem speeds (X : Family n) (hX : Regular X) (g δ : ℝ) (hg : g ∈ Ioo 0 1) (hδ : 0 < δ) :
    ∃ a : Fin n → ℝ, Speeds a ∧
      let L := load X g a
      let top := sSup (range L)
      top - (∑ i, a i * L i) ≤ δ ∧
      (∀ i j, L i ≤ L j ↔ a i ≤ a j) ∧
      ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → (∀ i j, a i < a j → w i ≤ w j) →
        top - 1 ≤ δ + (∑ i, a i*w i*(L i-1))/(∑ i, a i*w i) := by
  have hn := hX.1
  let : NeZero n := ⟨by omega⟩
  exact speeds_of_continuous (load X g) (load_cont hX hg)
    (fun _ ha => load_mem (fun _ hb _ hr => T_le_one hX hb hr) hX hg ha) δ hδ

end Sharp.FO.Choice
