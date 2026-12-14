module

public import ProphetSecretary.Proofs.Games.TrialChange
public import ProphetSecretary.Proofs.Games.TrialODE

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow Next
variable {G : Game} {B K s : ℝ} {S : State} {p f : Field}

variable {R L : Game} {j : ℕ} {g k : ℝ → ℝ}

theorem totalGain_eq {μ : Law} [IsFiniteMeasure μ] (hi : Integrable id μ) (v : ℝ) :
    totalGain μ v = ∫ x, max x v ∂μ := by
  have hh : Integrable (fun x => pos (x-v)) μ :=
    (hi.sub (integrable_const v)).sup (integrable_const 0)
  rw [totalGain,gain,← smul_eq_mul,← integral_const,← integral_add hh (integrable_const v)]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  simp only [pos]
  rcases le_total x v with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_add,max_eq_right h]
  · rw [max_eq_left (sub_nonneg.mpr h),sub_add_cancel,max_eq_left h]

theorem tangent {μ : Law} [IsFiniteMeasure μ] (hi : Integrable id μ)
    (u v : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    a * totalGain μ u - a * totalGain μ v ≤
      ∫ x, if x ≤ u then a * (u-v) else 0 ∂μ := by
  rw [totalGain_eq hi,totalGain_eq hi,← integral_const_mul,← integral_const_mul]
  have hu : Integrable (fun x => a * max x u) μ :=
    (hi.sup (integrable_const u)).const_mul a
  have hv : Integrable (fun x => a * max x v) μ :=
    (hi.sup (integrable_const v)).const_mul a
  have hw : Integrable (fun x => if x ≤ u then a * (u-v) else 0) μ :=
    (integrable_const _).indicator measurableSet_Iic
  rw [← integral_sub hu hv]
  refine integral_mono (hu.sub hv) hw fun x => ?_
  by_cases hx : x ≤ u
  · rw [ite_eq_left hx,max_eq_right hx,mul_sub]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_right x v) ha) _
  · rw [ite_eq_right hx,max_eq_left (le_of_not_ge hx)]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (le_max_left x v) ha)

theorem scale_nonneg (j : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ scale j s := by
  cases j <;> simp [scale,hs]

theorem upper_derivative (h : regular G B) (hr : regular R B) (hl : regular L B)
    (cr : Change G R j g) (cl : Change G L j k)
    (hj : j ∈ G.indices) (hS : (S : Set ℕ) ⊆ (G.without j).active)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    adjusted R j S s - adjusted L j S s +
      (G.ν.real univ + S.card/s)*diff R L j S s ≤
      (fee R g S s - fee L k S s) +
        (∫ x, if x ≤ price R j S s then diff R L j S s else 0 ∂G.ν) +
      ∑ i ∈ S, (∫ x, if x ≤ price R j (S.erase i) s then
        diff R L j (S.erase i) s else 0 ∂G.law i)/s := by
  have hg := adjusted_eq h hr cr hj hS (Ioo_subset_Ioc_self hs)
  have hk := adjusted_eq h hl cl hj hS (Ioo_subset_Ioc_self hs)
  have ha := scale_nonneg j hs.1.le
  have ht (T : State) (μ : Law) [IsFiniteMeasure μ] (hi : Integrable id μ) :
      scale j s * totalGain μ (continuation R (plus j T) s) -
      scale j s * totalGain μ (continuation L (plus j T) s) ≤
      ∫ x, if x ≤ price R j T s then diff R L j T s else 0 ∂μ := by
    rw [price_at _ _ _ (Ioo_subset_Icc_self hs)]
    exact tangent hi _ _ ha
  have : IsFiniteMeasure G.ν := ⟨h.2.2.2.1⟩
  have hw (i : ℕ) (hi : i ∈ S) :=
    let ho := (h.1.2.2.1 i (hS hi).1).1
    letI := ho.1
    div_le_div_of_nonneg_right (ht (S.erase i) (G.law i) ho.2.2) hs.1.le
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (ht S G.ν (stream_integrable h)))
    (Finset.sum_le_sum hw))
  simp only [diff,sub_div,Finset.sum_sub_distrib,mul_div_assoc,← Finset.mul_sum]
  linarith only [hg,hk]

end Sharp.PS.Trial
