module

public import ProphetSecretary.Proofs.Games.RaiseData
public import ProphetSecretary.Proofs.Games.ProphetLabelLaw
public import ProphetSecretary.Proofs.Games.TrialChange

/-! A trial after the clock of the raised label has the original
continuation price with both sources removed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Raise
open Game
variable {G : Game} {i : ℕ} {μ : Law} {B s : ℝ}

private theorem price_after (G : Game) (i j : ℕ) (μ : Law)
    {p : ℝ × ℝ} (hp : p.1 ≤ 1-s) (w : Sample) :
    (G.change i μ).W j (1-s) (refresh i p w) =
      G.v (((G.without (i+1)).without j).pending w (1-s)) s := by
  let S := ((G.without (i+1)).without j).pending w (1-s)
  have he : ((G.change i μ).without j).pending (refresh i p w) (1-s) = S := by
    ext k
    by_cases hk : k = i
    · simp [S,pending,without,refresh,hk,hp.not_gt]
    · simp [S,pending,without,refresh,change,hk]
  rw [W,he,sub_sub_cancel]
  unfold v
  refine Trial.equivalent_V rfl rfl rfl rfl ?_
  intro k hk
  exact Function.update_of_ne (show k ≠ i from fun h => hk.2.1.1.2 (congrArg Nat.succ h)) _ _

private theorem fixed_gain (h : G.bounded B) (hb : G.bonus = 0)
    (j : ℕ) (x : ℝ) (hs : s ∈ Icc 0 1) :
    Measurable (fun w => pos (x-G.W j s w)) ∧
      Integrable (fun w => pos (x-G.W j s w)) G.sample := by
  have := sample_prob h
  have hw : Measurable (fun w => G.W j s w) := by
    simpa only [Function.comp_def,id_eq,W_clamp _ _ _ hs] using
      (measurable_W h hb j).comp (measurable_id.prodMk (measurable_const (a:=s)))
  have hm : Measurable (fun w => pos (x-G.W j s w)) :=
    (measurable_const.sub hw).max measurable_const
  refine ⟨hm,Integrable.of_bound hm.aestronglyMeasurable |x| (.of_forall fun w => ?_)⟩
  rw [Real.norm_of_nonneg (show 0 ≤ pos _ from le_max_right _ _)]
  exact max_le ((sub_le_self _ (W_nonneg h hb j w hs)).trans (le_abs_self x)) (abs_nonneg x)

private theorem clock_gain (h : G.bounded B) (hi : i ∈ G.active)
    (hf : (G.change i μ).bounded B) (hb : G.bonus = 0) (j : ℕ) (x : ℝ)
    (hs : s ∈ Icc 0 1) :
    (1-s)*G.jointGain i j x s ≤
      ∫ w, pos (x-(G.change i μ).W j (1-s) w) ∂(G.change i μ).sample := by
  have := sample_prob h
  have : IsProbabilityMeasure μ := by
    simpa [change] using (hf.2.2.1 i hi).1.1
  let A := (Iic (1-s)) ×ˢ (univ : Set ℝ)
  have hA : MeasurableSet A := measurableSet_Iic.prod MeasurableSet.univ
  have ha : (uniform.prod μ).real A = 1-s := by
    unfold A
    rw [measureReal_prod_prod,probReal_univ,mul_one,uniform,measureReal_restrict_apply
      measurableSet_Iic,inter_comm,Ioc_inter_Iic,min_eq_right (sub_le_self 1 hs.1),
      Real.volume_real_Ioc_of_le (sub_nonneg.mpr hs.2),sub_zero]
  let g (w : Sample) := pos (x-(G.change i μ).W j (1-s) w)
  obtain ⟨hm,hg⟩ := fixed_gain hf hb j x (s:=1-s)
    ⟨sub_nonneg.mpr hs.2,sub_le_self 1 hs.1⟩
  have mp := Prophet.refresh_change h hi hf
  let f (z : (ℝ × ℝ) × Sample) := g (refresh i z.1 z.2)
  have hI : Integrable f ((uniform.prod μ).prod G.sample) :=
    (mp.integrable_comp hm.aestronglyMeasurable).mpr hg
  rw [← integral_pull mp hm,integral_prod f hI]
  have he : (∫ p, A.indicator (fun _ => G.jointGain i j x s) p ∂uniform.prod μ) =
      (1-s)*G.jointGain i j x s := by
    rw [integral_indicator_const _ hA,ha,smul_eq_mul]
  rw [← he]
  refine integral_mono ((integrable_const _).indicator hA) hI.integral_prod_left ?_
  intro p
  by_cases hp : p ∈ A
  · rw [indicator_of_mem hp]
    exact le_of_eq (integral_congr_ae (.of_forall fun w =>
      congrArg (fun z => pos (x-z)) (price_after G i j μ (p:=p) hp.1 w).symm))
  · rw [indicator_of_notMem hp]
    exact integral_nonneg fun _ => le_max_right _ _

theorem clock_lower {y : ℝ} (h : Setup G i y) (hf : (G.raised i y).Enlarged)
    (j : ℕ) (x : ℝ) (hs : s ∈ Icc 0 1) :
    (1-s)*G.jointGain i j x s ≤
      ∫ w, pos (x-(G.raised i y).W j (1-s) w) ∂(G.raised i y).sample := by
  obtain ⟨C,hb⟩ := hf.1
  exact clock_gain (Prize.widen h.bound (le_max_left G.V C)) h.active
    (Prize.widen hb (le_max_right G.V C)) h.unit.1.2.1 j x hs

end Sharp.PS.Raise
