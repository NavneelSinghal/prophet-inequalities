module

public import ProphetSecretary.Proofs.FO.DistinguishedReciprocal

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Big
open Polygon

variable (p : LocalScore)

def loss (t : ℝ) := p.cost*(1-p.a*t)
def residual (t x : ℝ) := x*(1-loss p t) - ∫ w in (0:ℝ)..x, p.y w

lemma activation {x : ℝ} (hx : 0 < x) (t : ℝ) :
    0 < residual p t x ↔ rho p x > loss p t := by
  rw [rho,ite_eq_right hx.ne',residual,sub_pos,gt_iff_lt,lt_sub_comm,
    div_lt_iff₀ hx, mul_comm]

lemma residual_zero (t : ℝ) : residual p t 0 = 0 := by simp [residual]

/-- At fixed t, the marginal switches from the baseline to the higher
coefficient at the last zero of x(1−loss)−Y(x). -/
lemma last_zero {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (hp : 0 < residual p t s) :
    ∃ b ∈ Icc 0 s, residual p t b = 0 ∧ ∀ x ∈ Ioc b s, 0 < residual p t x := by
  have hc : ContinuousOn (residual p t) (Icc 0 s) := by
    refine (continuousOn_id.mul continuousOn_const).sub ?_
    have h := intervalIntegral.continuousOn_primitive_interval' (int_y p le_rfl hs)
      (a := 0) (by rw [uIcc_of_le hs]; exact left_mem_Icc.mpr hs)
    rwa [uIcc_of_le hs] at h
  have closed := hc.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_singleton (x := (0:ℝ)))
  obtain ⟨b,⟨hb,hb'⟩,max⟩ := (isCompact_Icc.of_isClosed_subset closed inter_subset_left).exists_isMaxOn
    ⟨0,left_mem_Icc.mpr hs,residual_zero p t⟩ continuousOn_id
  refine ⟨b,hb,hb',?_⟩
  intro x hx
  by_contra! h
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hx.2
    (hc.mono (Icc_subset_Icc (hb.1.trans hx.1.le) le_rfl)) (show (0:ℝ) ∈ Icc _ _ from ⟨h,hp.le⟩)
  have zh : z ≤ b := max ⟨⟨hb.1.trans (hx.1.le.trans hz.1), hz.2⟩,hz'⟩
  exact hx.1.not_ge (hz.1.trans zh)

lemma int_x {x y t : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (ht : t ∈ unitI) :
    IntervalIntegrable (fun z => marginal p z t) volume x y := by
  have m : MonotoneOn (fun z => marginal p z t) (Ici 0) :=
    fun _ hu _ _ huv => marginal_mono p hu huv ht ht le_rfl
  exact (m.mono (by rw [uIcc_of_le h]; exact fun u hu => hx.trans hu.1)).intervalIntegrable

lemma inactive {b : ℝ} (hb : 0 ≤ b) (t : ℝ) (hn : residual p t b ≤ 0) :
    (∫ x in (0:ℝ)..b, marginal p x t) = b * kernelP p.a t := by
  have eq : EqOn (fun x => marginal p x t) (fun _ => kernelP p.a t) (uIoo (0:ℝ) b) := by
    rw [uIoo_of_le hb]
    intro x hx
    have hh := rho_mono p hx.1.le hb hx.2.le
    have hl : ¬rho p x > loss p t := fun h =>
      hn.not_gt ((activation p (hx.1.trans hx.2) t).mpr (h.trans_le hh))
    unfold loss at hl
    simp [marginal,ind,hl]
  rw [intervalIntegral.integral_congr_uIoo eq,intervalIntegral.integral_const,smul_eq_mul,sub_zero]

lemma activated {b s : ℝ} (hb : 0 ≤ b) (h : b ≤ s) (t : ℝ)
    (hp : ∀ x ∈ Ioc b s, 0 < residual p t x) :
    (∫ x in b..s, marginal p x t) =
    kernelP p.a t * ((s-b)+p.B*(residual p t s - residual p t b)) := by
  have eq : EqOn (fun x => marginal p x t)
      (fun x => kernelP p.a t * (1+p.B*((1-loss p t)-p.y x))) (uIoo b s) := by
    rw [uIoo_of_le h]
    intro x hx
    have a := (activation p (hb.trans_lt hx.1) t).mp (hp x ⟨hx.1,hx.2.le⟩)
    unfold loss at *
    simp only [marginal,ind,ite_eq_left a,mul_one]
    ring
  have iy := int_y p hb h
  rw [intervalIntegral.integral_congr_uIoo eq,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const
      ((intervalIntegrable_const.sub iy).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const iy]
  simp only [intervalIntegral.integral_const, smul_eq_mul,residual]
  rw [← intervalIntegral.integral_add_adjacent_intervals (int_y p le_rfl hb) iy]
  ring

/-- The integrated coefficient in the dual bound, free-order.tex:1156–1174. -/
lemma marginal_int {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ unitI) :
    (∫ x in (0:ℝ)..s, marginal p x t) =
      kernelP p.a t * (s+p.B*max (residual p t s) 0) := by
  rcases le_or_gt (residual p t s) 0 with hn|hp
  · rw [inactive p hs t hn,max_eq_right hn]; ring
  obtain ⟨b,hb,hz,h⟩ := last_zero p hs t hp
  rw [← intervalIntegral.integral_add_adjacent_intervals (int_x p le_rfl hb.1 ht)
    (int_x p hb.1 hb.2 ht),inactive p hb.1 t hz.le,activated p hb.1 hb.2 t h,
    hz,max_eq_left hp.le]
  ring

def linear (β x t : ℝ) := kernelP p.a t * (1+β*(1-p.y x))

/-- The removed moment contributes exactly β c a per unit length.
The positive-part estimate is applied only after that subtraction. -/
lemma moment {s t β : ℝ} (hs : 0 ≤ s) (ht : t ∈ unitI) (hβ : β ∈ Icc 0 p.B) :
    (∫ x in (0:ℝ)..s, linear p β x t) ≤
      (∫ x in (0:ℝ)..s, marginal p x t) + s*(β*p.cost*p.a) := by
  have iy := int_y p le_rfl hs
  have k : kernelP p.a t * (1-p.a*t) = p.a := div_mul_cancel₀ _ (den_pos p ht).ne'
  have r : β*residual p t s ≤ p.B*max (residual p t s) 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ.1).trans
      (mul_le_mul_of_nonneg_right hβ.2 (le_max_right _ _))
  have b := mul_le_mul_of_nonneg_left r (show 0 ≤ kernelP p.a t from
    div_nonneg p.ha.1.le (den_pos p ht).le)
  unfold linear
  rw [marginal_int p hs ht,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const
      ((intervalIntegrable_const.sub iy).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const iy]
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  unfold residual loss at *
  linear_combination b + s*β*p.cost*k

end Sharp.FO.Big
