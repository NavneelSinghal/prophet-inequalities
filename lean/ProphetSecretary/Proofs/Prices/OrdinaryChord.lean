module

public import ProphetSecretary.Proofs.Prices.OrdinaryRanges
public import ProphetSecretary.Proofs.Games.CalLabelLaw
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Ordinary
open Game PS
variable {E : Normal} {x : ℝ} {n : ℕ}

open Area
private def region (E : Normal) := {w : Sample | E.G.rivals 1 w ≤ top E}

private theorem meas (E : Normal) : MeasurableSet (region E) :=
  measurableSet_le (Contact.rivals_meas _ _) measurable_const

private theorem region_mass (h : E.valid) : E.G.sample.real (region E) = E.F (top E) := by
  simp only [region,Area.rivals]
  exact (project h).measureReal_preimage (F_meas E _).nullMeasurableSet

private def slack (E : Normal) (w : Sample) :=
  pos (top E - E.G.rivals 1 w) - pos (E.d - E.G.rivals 1 w)

private theorem expectation (h : E.valid) :
    Integrable (slack E) E.G.sample ∧
    (∫ w, slack E w ∂E.G.sample) = (data E).I/c + E.q*(top E-E.d) := by
  have hi (x : ℝ) : Integrable (fun w => pos (x-E.G.rivals 1 w)) E.G.sample := by
    simp_rw [Area.rivals]
    exact (project h).integrable_comp_of_integrable (excess_int h _)
  refine ⟨(hi _).sub (hi _),?_⟩
  unfold slack
  rw [integral_sub (hi _) (hi _),area_eq h,mul_div_cancel_left₀ _ c_pos.ne']
  change E.G.excess 1 (top E) - E.G.excess 1 E.d = _
  rw [excess_d h]
  ring

private theorem chord {d b y z : ℝ} (hd : d < b) (hy : y ∈ Icc d b) (hz : z ≤ b) :
    max y z ≤ b - (b-y)/(b-d)*(pos (b-z)-pos (d-z)) := by
  have hf : (b-y)/(b-d) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hy.2) (sub_pos.mpr hd).le,
    (div_le_one (sub_pos.mpr hd)).mpr (by linarith only [hy.1])⟩
  have h1 : pos (b-z)-pos (d-z) ≤ b-d := by
    rw [pos,max_eq_left (sub_nonneg.mpr hz)]
    linarith only [show d-z ≤ pos (d-z) from le_max_left _ _]
  have h2 : pos (b-z)-pos (d-z) ≤ b-z := by
    rw [pos,max_eq_left (sub_nonneg.mpr hz)]
    exact sub_le_self _ (le_max_right _ _)
  refine max_le ?_ ?_
  · have hh := mul_le_mul_of_nonneg_left h1 hf.1
    rw [div_mul_cancel₀ _ (sub_pos.mpr hd).ne'] at hh
    linarith
  · linarith only [mul_le_mul hf.2 h2
      (show 0 ≤ pos (b-z)-pos (d-z) from sub_nonneg.mpr
        (max_le_max (sub_le_sub_right hd.le _) le_rfl)) zero_le_one]



private theorem truncated (h : E.valid) (hb : E.d < top E) :
    (∫ w in region E, E.G.M w ∂E.G.sample) ≤
      E.q*(data E).db + (data E).r*top E - (1-(data E).θ)*(data E).I/c := by
  have := D_prob h
  have := sample_prob (bound h)
  let f := fun p : ℝ × ℝ => (top E - p.2)/(top E-E.d)
  have hy : Integrable (fun p : ℝ × ℝ => p.2) (uniform.prod E.D) :=
    (show Integrable (fun y => y) E.D from ((bound h).2.2.1 0 (active h)).1.2.2).comp_snd _
  have hi : Integrable f (uniform.prod E.D) := ((integrable_const _).sub hy).div_const _
  have hf : (∫ p, f p ∂uniform.prod E.D) = 1 - (data E).θ := by
    unfold f
    rw [integral_div,integral_sub (integrable_const _) hy,integral_const,
      integral_fun_snd (fun y => y),probReal_univ,probReal_univ,one_smul,one_smul]
    change _ = 1 - ((∫ y, y ∂E.D)-E.d)/(top E-E.d)
    rw [eq_sub_iff_add_eq,← add_div,sub_add_sub_cancel,div_self (sub_pos.mpr hb).ne']
  have hr : MeasurePreserving (fun z => refresh 0 z.1 z.2)
      ((uniform.prod E.D).prod E.G.sample) E.G.sample := by
    simpa [clocks,active h,Normal.D] using refresh_map (bound h) 0
  let L := (region E).indicator (fun _ => top E)
  have hL : Integrable L E.G.sample := (integrable_const _).indicator (meas E)
  have he : (∫ w, L w ∂E.G.sample) = E.F (top E)*top E := by
    rw [show L = _ from rfl,integral_indicator (meas E),setIntegral_const,region_mass h,smul_eq_mul]
  have hi' := hi.mul_prod (expectation h).1
  have hL' := hL.comp_snd (uniform.prod E.D)
  rw [← integral_indicator (meas E), ← integral_pull hr (E.G.measurable_M.indicator (meas E))]
  calc
    _ ≤ ∫ z, L z.2 - f z.1 * slack E z.2 ∂(uniform.prod E.D).prod E.G.sample := by
      refine integral_mono_ae (hr.integrable_comp_of_integrable
        ((integrable_M (bound h)).indicator (meas E))) (hL'.sub hi') ?_
      have hy' := (measurePreserving_snd.comp
        (measurePreserving_fst (μ := uniform.prod E.D) (ν := E.G.sample))).quasiMeasurePreserving
      have hw := (measurePreserving_snd (μ := uniform.prod E.D) (ν := E.G.sample)).quasiMeasurePreserving
      filter_upwards [hy'.ae (Early.D_ge h),hy'.ae (D_le_top h),
        hw.ae (amounts_bounded (bound h))] with z h1 h2 hz
      have hfr := Cal.Label.fresh_max (active h) z.1.2 z.1.1 z.2 hz (bound h).1
      have hh : refresh 0 z.1 z.2 ∈ region E ↔ z.2 ∈ region E := by
        change E.G.rivals 1 _ ≤ _ ↔ E.G.rivals 1 _ ≤ _
        rw [show E.G.rivals 1 (refresh 0 z.1 z.2) = E.G.rivals 1 z.2 from hfr.2]
      by_cases hw' : z.2 ∈ region E
      · rw [indicator_of_mem (hh.mpr hw'),show L z.2 = top E from indicator_of_mem hw' _]
        exact hfr.1.le.trans (chord hb ⟨h1,h2⟩ hw')
      · have ho : top E < E.G.rivals 1 z.2 := lt_of_not_ge hw'
        rw [indicator_of_notMem (mt hh.mp hw'),show L z.2 = 0 from indicator_of_notMem hw' _]
        simp [slack,pos,max_eq_right (sub_nonpos.mpr ho.le),
          max_eq_right (sub_nonpos.mpr (hb.trans ho).le)]
    _ = _ := by
      rw [integral_sub hL' hi',integral_fun_snd L,probReal_univ,one_smul,
        integral_prod_mul,he,hf,(expectation h).2,Data.db]
      change _ = E.q * (E.d + (data E).θ * (top E - E.d)) +
        (E.F (top E) - E.q)*top E - (1-(data E).θ)*(data E).I/c
      ring


theorem chord_bounds (h : E.valid) (hb : E.d < top E)
    (ht : ∀ A : Set Sample, MeasurableSet A → 0 < E.G.sample.real A →
      let β := E.G.sample.real A
      sqrt (1+c*β^2/(1-c))-1 ≤ ∫ w in A, E.G.M w ∂E.G.sample) :
    let u := data E
    u.V ≤ (u.g*(1+u.q*u.db+u.r*u.b)-(1-u.θ)*u.I)/(1-u.g*u.z) ∧
    sqrt (1+u.g*(u.q+u.r)^2/(1-u.g))-1 ≤ u.q*u.db+u.r*u.b-(1-u.θ)*u.I/u.g := by
  have := sample_prob (bound h)
  have he : (data E).q + (data E).r = E.G.sample.real (region E) := by
    rw [region_mass h,q_eq h]
    change E.q + (E.F (top E) - E.q) = _
    ring
  have hf : 0 < E.G.sample.real (region E) := by
    rw [region_mass h]
    have := sample_prob (obound h)
    exact (q_range h).1.trans_le (measureReal_mono (fun _ hw =>
      le_trans (le_of_eq hw) ((d_pos h).trans hb).le))
  have hc : E.G.sample.real (region E)ᶜ = (data E).z := by
    rw [probReal_compl_eq_one_sub (meas E),region_mass h,z_eq h]
  have hw := truncated h hb
  refine ⟨?_,?_⟩
  · have hhi : (∫ w in (region E)ᶜ, E.G.M w ∂E.G.sample) ≤ (data E).z * E.G.V := by
      have hh := integral_mono_ae (integrable_M (bound h)).restrict
        (integrable_const E.G.V) (ae_restrict_of_ae (s := (region E)ᶜ) (M_le (bound h)))
      rwa [setIntegral_const,hc,smul_eq_mul] at hh
    have hu := h.1.2.2
    rw [h.2.2.2.2.1, ← integral_add_compl (meas E) (integrable_M (bound h))] at hu
    have hn : 0 < 1-c*(data E).z := by
      rw [z_eq h,← region_mass h]
      exact sub_pos.mpr ((mul_le_of_le_one_right c_pos.le (sub_le_self _ hf.le)).trans_lt c_lt_one)
    rw [q_eq h]
    apply (le_div_iff₀ hn).mpr
    have hh := mul_le_mul_of_nonneg_left (add_le_add hw hhi) c_pos.le
    rw [mul_add,mul_add,mul_sub,← mul_div_assoc,mul_div_cancel_left₀ _ c_pos.ne'] at hh
    change E.G.V * (1-c*(data E).z) ≤
      c * (1+E.q*(data E).db+(data E).r*top E) - (1-(data E).θ)*(data E).I
    linarith only [hh,hu]
  · rw [he,q_eq h]
    exact (ht _ (meas E) hf).trans hw


end Sharp.Prices.Ordinary
