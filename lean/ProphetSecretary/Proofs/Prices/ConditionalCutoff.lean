module

public import ProphetSecretary.Proofs.Prices.ConditionalData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cutoff at the ordinary lower endpoint, ran.tex:202–242.
The chord bound on the generating function follows from finite products.
The same running reward applies when some of the labels are missing. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Conditional
open Game PS

variable {E : Normal}

private theorem finite_chord {ι : Type} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    {g z : ℝ} (hg : 0 ≤ g) (hz : z ∈ Icc (0:ℝ) 1) (S : Finset ι) :
    exp (g*z) * ∏ i ∈ S, (1+f i*z) ≤
      1 + z*(exp g * ∏ i ∈ S, (1+f i*1) - 1) := by
  induction S using Finset.induction_on with
  | empty =>
    have he := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ g) (sub_nonneg.mpr hz.2)
      hz.1 (sub_add_cancel 1 z)
    simp only [smul_eq_mul,mul_zero,zero_add,exp_zero] at he
    rw [Finset.prod_empty,Finset.prod_empty,mul_one,mul_one,mul_comm g]
    linarith
  | @insert i S hi ih =>
    let K := exp g * ∏ j ∈ S, (1 + f j * 1)
    have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr hg)
      (Finset.one_le_prod₀ fun j _ => le_add_of_nonneg_right (by simpa using hf j))
    rw [Finset.prod_insert hi,Finset.prod_insert hi,mul_left_comm (exp (g*z)),
      mul_left_comm (exp g)]
    refine (mul_le_mul_of_nonneg_left ih
      (add_nonneg zero_le_one (mul_nonneg (hf i) hz.1))).trans ?_
    change (1+f i*z)*(1+z*(K-1)) ≤ 1+z*((1+f i*1)*K-1)
    linarith only [mul_nonneg (mul_nonneg (hf i) hz.1)
      (mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hK))]

private theorem chord (h : E.valid) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    (shifted E).generating E.ordinary.active 1 z ≤
      1 + z * ((shifted E).generating E.ordinary.active 1 1 - 1) := by
  have hp {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) := First.odds_prod (unit h) (Subset.refl _) (labels h) hx
  let g := (shifted E).γ
  have ht (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :=
    (show Tendsto (fun S : Finset E.ordinary.active => ∏ i ∈ S, (1+(shifted E).odds i*x))
      atTop (𝓝 (∏' i : E.ordinary.active, (1+(shifted E).odds i*x))) from (hp hx).hasProd)
  simp only [Normal.generating,one_mul, mul_one (shifted E).γ]
  refine le_of_tendsto_of_tendsto' ((ht z hz).const_mul (exp (g*z)))
    ((((ht 1 (right_mem_Icc.mpr zero_le_one)).const_mul (exp g)).sub_const 1).const_mul z |>.const_add 1) ?_
  exact fun S => finite_chord (fun i : E.ordinary.active => (shifted E).odds i)
    (fun i => First.odds_nonneg (labels h _ i.property).1) (g := g) measureReal_nonneg hz S

private theorem inv_eq (h : E.valid) :
    ((shifted E).generating E.ordinary.active 1 1)⁻¹ = E.q := by
  have := show IsFiniteMeasure E.G.ν from ⟨(First.stream_pos (Cutoff.unit h)).1⟩
  have := show IsFiniteMeasure E.ordinary.ν from ⟨(First.stream_pos (unit h)).1⟩
  have hr := First.reach_prob (S:=E.ordinary.active) (unit h) (Subset.refl _) (right_mem_Ioc.mpr zero_lt_one)
    (labels h) (left_mem_Icc.mpr zero_le_one)
  have he : (shifted E).G.subset E.ordinary.active 1 = E.ordinary := by
    simp [shifted,Game.subset]
  have hb : E.ordinary.bounded E.G.V := bounded_without h.2.2.2.1 1
  have hz : (shifted E).generating E.ordinary.active 1 0 = 1 := by simp [Normal.generating]
  rw [he,sub_zero,First.reach_law hb (right_mem_Icc.mpr zero_le_one),hz,mul_one] at hr
  rw [Normal.q_eq h.2.2.2.1,← hr]
  simp only [one_mul]
  rfl

private theorem duration (h : E.valid) :
    E.q * (∫ z in (0:ℝ)..1, (shifted E).generating E.ordinary.active 1 z) ≤ (1+E.q)/2 := by
  have hq : E.q ∈ Ioo 0 1 := h.2.2.2.2.2.2.2.2.2.2.1
  let L := (shifted E).generating E.ordinary.active 1 1
  have he : E.q * L = 1 := by
    rw [← inv_eq h]
    exact inv_mul_cancel₀ (show 0 < L from
      zero_lt_one.trans_le (First.generating_bounds (unit h) (Subset.refl _)
        (right_mem_Ioc.mpr zero_lt_one) (labels h) (right_mem_Icc.mpr zero_le_one)).1).ne'
  have ht : IntervalIntegrable (fun z : ℝ => z*(L-1)) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hh := intervalIntegral.integral_mono_on zero_le_one
    (First.generating_integrable (unit h) (Subset.refl _) (right_mem_Ioc.mpr zero_lt_one)
      (labels h)) ((intervalIntegrable_const (c := (1:ℝ))).add ht) (fun _ hz => chord h hz)
  rw [intervalIntegral.integral_add intervalIntegrable_const ht,
    intervalIntegral.integral_const,intervalIntegral.integral_mul_const,integral_id,smul_eq_mul] at hh
  exact (mul_le_mul_of_nonneg_left hh hq.1.le).trans (by linarith only [he])

private theorem mean_le (h : E.valid) :
    (∫ z, amount (E.ordinary.play firstPositive z) ∂uniform.prod E.ordinary.sample) ≤ E.Mo := by
  have hb : E.ordinary.bounded E.G.V := bounded_without h.2.2.2.1 1
  have := sample_prob hb
  have hr := legal_firstPositive hb (unit h).2.2
  have he : (∫ z, E.ordinary.M z.2 ∂uniform.prod E.ordinary.sample) = E.Mo := by
    rw [integral_fun_snd,probReal_univ,one_smul]
    rfl
  rw [← he]
  refine integral_mono_ae (Clip.integrable_amount hb hr) ((integrable_M hb).comp_snd uniform) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (amounts_bounded hb)] with z hz
  rcases E.ordinary.play_mem_or_expiry firstPositive z with ha|ha
  · exact Cut.mem_event_le hz hb.1 ha
  rw [ha]
  exact E.ordinary.M_nonneg _

private theorem threshold (h : E.valid) (hσ : 0 < (data E).σ E.a) :
    E.Mo + (data E).σ E.a * ((1+E.q)/2) = E.a := by
  have hq : E.q ∈ Ioo 0 1 := h.2.2.2.2.2.2.2.2.2.2.1
  have hq' : (data E).q = E.q := by
    change exp (- -log E.q) = E.q
    rw [neg_neg,exp_log hq.1]
  have hs : (data E).σ E.a = 2*pos (E.a-E.Mo)/(1+E.q) := by
    rw [Data.σ,hq']
    change 2*pos (min E.a E.a-E.Mo)/(1+E.q) + pos (E.a-max E.a E.Mo) = _
    rw [min_self,show pos (E.a-max E.a E.Mo) = 0 from
      max_eq_right (sub_nonpos.mpr (le_max_left _ _)),add_zero]
  have hp : 0 < 1+E.q := add_pos zero_lt_one hq.1
  have hm : 0 ≤ E.a-E.Mo := by
    by_contra! hh
    rw [hs,pos,max_eq_right hh.le,mul_zero,zero_div] at hσ
    exact hσ.false
  rw [hs,pos,max_eq_left hm,← mul_div_assoc,div_mul_cancel₀ _ hp.ne']
  ring

theorem cutoff (h : E.valid) (_hb : E.d < top E) (hσ : 0 < (data E).σ E.a) :
    (shifted E).B E.ordinary.active 1 + ((data E).σ E.a - 1) *
      (∫ z in (0:ℝ)..1, (shifted E).generating E.ordinary.active 1 z) ≤ E.a := by
  have hb : E.ordinary.bounded E.G.V := bounded_without h.2.2.2.1 1
  have he : (shifted E).G.subset E.ordinary.active 1 = E.ordinary := by
    simp [shifted,Game.subset]
  have ho : (1:ℝ) ∈ Ioc 0 1 := right_mem_Ioc.mpr zero_lt_one
  have hf := First.formula (S:=E.ordinary.active) (unit h) (Subset.refl _) ho
    (a_pos h).le (marks h) (labels h)
  have ht := First.elapsed_eq (S:=E.ordinary.active) (unit h) (Subset.refl _) ho (labels h)
  dsimp only at hf ht
  rw [he,inv_eq h] at ht
  rw [he,inv_eq h,Clip.reward_parts hb (unit h).1.2.1
    (legal_firstPositive hb (unit h).2.2),ht,show E.ordinary.J = 1 from h.2.1,one_mul,
    show (shifted E).d = E.a from rfl] at hf
  have hq : E.q ∈ Ioo 0 1 := h.2.2.2.2.2.2.2.2.2.2.1
  apply le_of_mul_le_mul_left _ hq.1
  linarith only [hf,threshold h hσ,mean_le h,mul_le_mul_of_nonneg_left (duration h) hσ.le]

theorem cutoff_sub (h : E.valid) (hb : E.d < top E) (hσ : 0 < (data E).σ E.a)
    {S : Set ℕ} (hS : S ⊆ E.ordinary.active) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    (shifted E).B S s + ((data E).σ E.a - s) *
      (∫ z in (0:ℝ)..1, (shifted E).generating S s z) ≤ E.a := by
  have hu := unit h
  have hd := (a_pos h).le
  have hB : (shifted E).G.bounded E.G.V := bounded_without h.2.2.2.1 1
  have hl := fun i hi => labels h i (hS hi)
  have ho : (1:ℝ) ∈ Ioc 0 1 := right_mem_Ioc.mpr zero_lt_one
  have ha : E.ordinary.active ⊆ (shifted E).G.active := Subset.refl _
  have hx : 0 ≤ ∫ y, y-(shifted E).d ∂(shifted E).G.ν :=
    integral_nonneg_of_ae ((marks h).mono fun _ hy => sub_nonneg.mpr hy)
  refine le_trans ?_ (cutoff h hb hσ)
  unfold Normal.B
  rw [add_right_comm,add_right_comm _ _ ((_ - (1:ℝ)) * _),← add_mul,← add_mul]
  apply add_le_add
  · exact mul_le_mul (by linarith only [mul_le_mul_of_nonneg_left hs.2 hx])
      (First.generating_integral_mono hu ha ho (labels h) hS hs)
      (First.generating_integral_nonneg hu hS hs hl) (by linarith only [hx,hσ])
  let e : S → E.ordinary.active := fun i => ⟨i,hS i.property⟩
  refine Summable.tsum_le_tsum_of_inj e
    (fun _ _ he => Subtype.ext (congrArg (fun x : E.ordinary.active => x.val) he))
    ?_ ?_ (First.B_sum hu hS hs hd hl) (First.B_sum hu ha ho hd (labels h))
  · intro i _
    exact mul_nonneg (First.coeff_bounds hB i.property hd (labels h _ i.property)).1
      (First.generating_integral_nonneg hu (fun _ hj => hj.1) ho (fun j hj => labels h j hj.1))
  · intro i
    exact mul_le_mul_of_nonneg_left (First.generating_integral_mono hu
      (S:=E.ordinary.active \ {(e i).val}) (fun _ hj => hj.1) ho (fun j hj => labels h j hj.1)
      (fun _ hj => ⟨hS hj.1,hj.2⟩) hs)
      (First.coeff_bounds hB (hS i.property) hd (hl _ i.property)).1

end Sharp.Prices.Conditional
