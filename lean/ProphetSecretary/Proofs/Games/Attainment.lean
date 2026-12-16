module

public import ProphetSecretary.Proofs.Games.Sample
public import ProphetSecretary.Proofs.Finite.Half
import Mathlib.Tactic.Linarith

/-! The nonattainment argument in ps/conclusion.tex. If the ordinary labels
have no positive mass, the positive ordinary rate must come from the
stream. A sequence of bounded length would force a zero stream. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical ENNReal Topology

namespace Sharp.PS

theorem stream_ne_zero (E : Normal) (h : E.valid)
    (hl : ∀ i ∈ E.ordinary.active, E.pᵢ i = 0) : E.G.ν ≠ 0 := by
  intro hν
  obtain ⟨_,_,_,hb,_,_,_,_,_,_,hq,_⟩ := h
  have ho : E.ordinary.bounded E.G.V := Game.bounded_without hb 1
  have := Game.sample_prob ho
  have all : {ω | E.O ω = 0} =ᵐ[E.ordinary.sample] univ := by
    refine ae_eq_univ.mpr ?_
    exact ae_iff.mp (Game.M_zero_ae ho hν hl)
  have he : E.q = 1 := by
    unfold Normal.q prob
    rw [measureReal_congr all, probReal_univ]
  exact hq.2.ne he

theorem approaching_of_eq {n : ℕ} (hn : 1 ≤ n) (he : c = psAt n) : approaching n := by
  have hb : BddBelow (Finite.ratios n) := by
    refine ⟨1/2, ?_⟩
    rintro _ ⟨X,hX,rfl⟩
    exact Finite.finite_half X hX
  obtain ⟨u,_,hu,hmem⟩ := exists_seq_tendsto_sInf (Finite.ratios_nonempty n hn) hb
  change ∀ k, ∃ X : Family n, Valid X ∧ u k = secretary X / prophet X at hmem
  choose X hX heq using hmem
  refine ⟨fun _ => n,X,fun k => ⟨le_rfl,hX k⟩,?_⟩
  rw [he, ← funext heq]
  exact hu

theorem strict_of_attainment
    (ha : ∀ n, approaching n → ∃ E : Normal, E.valid ∧ E.G.underCount n)
    (hl : ∀ E : Normal, E.valid → ∀ i ∈ E.ordinary.active, E.pᵢ i = 0)
    (n : ℕ) (hn : 1 ≤ n) : c < psAt n := by
  apply lt_of_le_of_ne (Finite.c_le_psAt n hn)
  intro he
  obtain ⟨E,h,hcount⟩ := ha n (approaching_of_eq hn he)
  exact stream_ne_zero E h (hl E h) hcount.2.2


theorem p_summable (E : Normal) (h : E.valid) :
    Summable (fun i : E.ordinary.active => E.pᵢ i) := by
  let f (i : ℕ) := if i ∈ E.ordinary.active then
      (E.G.law i).restrict (Ioi 0) else (0 : Law)
  have hc : E.ordinary.finiteCount :=
    (Game.intensity_active_subset E.G (S := E.ordinary.active) (fun _ hi => hi.1) _).trans_lt
      h.2.2.1
  change (E.G.ν + Measure.sum f) (Ioi 0) < ⊤ at hc
  rw [add_apply,Measure.sum_apply _ measurableSet_Ioi] at hc
  have ha := ENNReal.summable_toReal (f := fun i => f i (Ioi 0))
    ((le_add_left le_rfl).trans_lt hc).ne
  refine (ha.subtype (fun i => i ∈ E.ordinary.active)).congr ?_
  intro i
  simp [f,i.property, Normal.pᵢ, measureReal_def, Measure.restrict_apply measurableSet_Ioi]

theorem p_nonneg (E : Normal) (i : ℕ) : 0 ≤ E.pᵢ i := measureReal_nonneg

theorem k_ge_p (E : Normal) (h : E.valid) (i : E.ordinary.active) :
    E.pᵢ i ≤ E.kᵢ i := by
  have hi : E.pᵢ i < 1 := h.2.2.2.2.2.2.2.2.2.1 _ i.property
  unfold Normal.kᵢ
  linarith [Real.log_le_sub_one_of_pos (sub_pos.mpr hi)]

theorem pk_summable (E : Normal) (h : E.valid) :
    Summable (fun i : E.ordinary.active => E.pᵢ i * E.kᵢ i) := by
  have hs := p_summable E h
  apply Summable.of_norm_bounded_eventually hs
  filter_upwards [hs.tendsto_cofinite_zero.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/2))] with i hi
  change E.pᵢ i < 1/2 at hi
  have hk : E.kᵢ i ≤ 1 := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2⁻¹)
        (show (2:ℝ)⁻¹ ≤ 1-E.pᵢ i by linarith)
    rw [Real.log_inv] at hh
    unfold Normal.kᵢ
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp := p_nonneg E i
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (hp.trans (k_ge_p E h i)))]
  exact mul_le_of_le_one_right hp hk

/-- Last step of thm:fixed. Finite intensity makes the nonnegative
penalty summable, so its vanishing forces each success probability to vanish. -/
theorem consequences_of_excess (E : Normal) (h : E.valid)
    (hx : C * E.G.P + 0.000001 * (∑' i : E.ordinary.active, E.pᵢ i * E.kᵢ i) ≤ E.G.V) :
    c = C ∧ ∀ i ∈ E.ordinary.active, E.pᵢ i = 0 := by
  have hp : 0 < E.G.P := add_pos_of_pos_of_nonneg h.1.2.1
    (integral_nonneg (E.G.M_nonneg))
  have hk (i : E.ordinary.active) : 0 ≤ E.pᵢ i * E.kᵢ i :=
    mul_nonneg (p_nonneg E i) ((p_nonneg E i).trans (k_ge_p E h i))
  rw [h.1.2.2] at hx
  have heq : c = C := le_antisymm Finite.c_le_C ((mul_le_mul_iff_left₀ hp).mp
    ((le_add_of_nonneg_right (mul_nonneg (by norm_num) (tsum_nonneg hk))).trans hx))
  refine ⟨heq, fun i hi => ?_⟩
  have hle := (pk_summable E h).le_tsum ⟨i,hi⟩ (fun j _ => hk j)
  rw [heq] at hx
  have hs : E.pᵢ i * E.kᵢ i ≤ 0 := hle.trans (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left (k_ge_p E h ⟨i,hi⟩) (p_nonneg E i)]


end Sharp.PS
