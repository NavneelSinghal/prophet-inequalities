module

public import ProphetSecretary.Proofs.Games.TrialDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-! Lower bound for the gain from restoring a finite band of stream offers. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor
open Game Trial

variable {G : Game} {μ : Law} [IsFiniteMeasure μ]

private def path (G : Game) (μ : Law) (t : ℝ) :=
  G.addStream (ENNReal.ofReal t • μ)

omit [IsFiniteMeasure μ] in
private theorem next {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
    ENNReal.ofReal t • μ = ENNReal.ofReal s • μ + ENNReal.ofReal (t-s) • μ := by
  rw [← add_smul,← ENNReal.ofReal_add hs (sub_nonneg.mpr ht),add_sub_cancel]

private theorem cont (hJ : 0 < G.J) (hm : Integrable id μ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, (path G μ t).Enlarged) :
    ContinuousOn (fun t => (path G μ t).V) (Icc (0:ℝ) 1) := by
  have hk : 0 ≤ budget μ 0 :=
    add_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)
  have he (t : ℝ) : (path G μ t).v G.active 1 = (path G μ t).V := by
    simp [v,Game.subset,path,addStream]
  have hl (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
      dist (path G μ t).V (path G μ s).V ≤ budget μ 0 * dist t s := by
    have hc : Trial.Shift (path G μ s) (path G μ t) 0 μ 0 (t-s) := by
      refine ⟨rfl,rfl,fun _ _ => rfl,fun h => (h rfl).elim,?_⟩
      simp only [marks,path,addStream,smul_zero,add_zero,next hs.1 hst,add_assoc]
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst),mul_comm,← he,← he]
    exact v_change finite_bound (hf s hs) (hf t ht) hJ hm (by simp) (Or.inl rfl) hc
      (sub_nonneg.mpr hst) _ Subset.rfl _ ⟨zero_le_one,le_rfl⟩
  refine (LipschitzOnWith.of_dist_le_mul (K:=⟨budget μ 0,hk⟩) ?_).continuousOn
  intro t ht s hs
  rcases le_total s t with hst|hst
  · exact hl s t hs ht hst
  · rw [dist_comm,dist_comm t s]
    exact hl t s ht hs hst

/-- Restore the remaining fraction in a unit interval, then convert the
right derivative back to the original stream parameter. -/
private theorem right (hJ : 0 < G.J) (hm : Integrable id μ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, (path G μ t).Enlarged) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (fun s => (path G μ s).V) (∫ x, (path G μ t).A 0 x ∂μ) (Ici t) t := by
  let d := 1-t
  have hd : 0 < d := sub_pos.mpr ht.2
  let F (u : ℝ) := path G μ (t+u*d)
  have hu (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :
      (F u).Enlarged ∧ Trial.Shift (path G μ t) (F u) 0 (ENNReal.ofReal d • μ) 0 u := by
    have hpos := mul_nonneg hu.1.le hd.le
    have hlo : t ≤ t+u*d := le_add_of_nonneg_right hpos
    have hhi : t+u*d ≤ 1 := by
      calc
        _ ≤ t+d := add_le_add_right (mul_le_of_le_one_left hd.le hu.2) _
        _ = 1 := add_sub_cancel ..
    refine ⟨hf _ ⟨ht.1.trans hlo,hhi⟩,rfl,rfl,fun _ _ => rfl,fun h => (h rfl).elim,?_⟩
    simp only [marks,F,path,addStream,smul_zero,add_zero,ENNReal.ofReal_add ht.1 hpos,
      ENNReal.ofReal_mul hu.1.le,add_smul,smul_smul,add_assoc]
  have : IsFiniteMeasure (ENNReal.ofReal d • μ) :=
    ⟨by
      rw [smul_apply,smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hD := Trial.first (hf t (Ico_subset_Icc_self ht)) hJ 0 (Or.inl rfl)
    (ENNReal.ofReal d • μ) 0 (hm.smul_measure ENNReal.ofReal_ne_top) (by simp) F
    (by simp [F]) hu
  rw [integral_zero_measure,sub_zero,integral_smul_measure,ENNReal.toReal_ofReal hd.le,
    smul_eq_mul] at hD
  let p (x : ℝ) := (x-t)/d
  have hp : HasDerivWithinAt p (1/d) (Ici t) t :=
    (((hasDerivAt_id' t).sub_const t).div_const d).hasDerivWithinAt
  have hmap : MapsTo p (Ici t) (Ici 0) := fun x hx => div_nonneg (sub_nonneg.mpr hx) hd.le
  have hp0 : p t = 0 := by simp [p]
  have hr := HasDerivWithinAt.comp t (h := p) (h₂ := fun u => (F u).V)
    (h₂' := d * ∫ x, (path G μ t).A 0 x ∂μ) (s':=Ici 0) (by rw [hp0]; exact hD) hp hmap
  have hx (x : ℝ) : t+p x*d = x := by unfold p; rw [div_mul_cancel₀ _ hd.ne',add_sub_cancel]
  rw [mul_one_div,mul_comm d,mul_div_cancel_right₀ _ hd.ne'] at hr
  simpa only [Function.comp_def,F,hx] using hr

theorem band_gain {a : ℝ} (h : G.Enlarged) (hJ : 0 < G.J) (hm : Integrable id μ)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, (G.addStream (ENNReal.ofReal t • μ)).Enlarged)
    (ha : ∀ t ∈ Icc (0:ℝ) 1, a ≤ ∫ x, (G.addStream (ENNReal.ofReal t • μ)).A 0 x ∂μ) :
    a ≤ (G.addStream μ).V - G.V := by
  have h0 : path G μ 0 = G := by simp [path,addStream]
  have h1 : path G μ 1 = G.addStream μ := by simp [path]
  have hF (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (path G μ t).Enlarged := by
    rcases ht.1.eq_or_lt with rfl|_
    · rwa [h0]
    · exact hf t ht
  have hd (t : ℝ) (_ : t ∈ Ico (0:ℝ) 1) :
      HasDerivWithinAt (fun s => a*s+G.V) a (Ici t) t := by
    simpa using (((hasDerivAt_id' t).const_mul a).add_const G.V).hasDerivWithinAt (s:=Ici t)
  have hu := image_le_of_deriv_right_le_deriv_boundary (f:=fun s => a*s+G.V) (f':=fun _ => a)
    (continuousOn_const.mul continuousOn_id |>.add continuousOn_const) hd
    (by simp [h0]) (cont hJ hm hF)
    (B':=fun t => ∫ x, (path G μ t).A 0 x ∂μ) (fun _ ht => right hJ hm hF ht)
    (fun t ht => ha t (Ico_subset_Icc_self ht)) (right_mem_Icc.mpr zero_le_one)
  simpa only [mul_one,h1,le_sub_iff_add_le] using hu

end Sharp.PS.Floor
