module

public import ProphetSecretary.Proofs.Windows.SingleFeasible

/-! Compare the two averages K by splitting at a point where H has
the value of the second average. This implements the covariance argument
including the unit atom at the right endpoint. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Single
open Percentile Variation

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

variable {D L : Fn} {p : Weights} {g Y : ℝ}

def dens (G : Fn) (b Y x : ℝ) := 1/(ζ G b Y x)^2
def mass (G : Fn) (b Y : ℝ) := ∫ z in (0:ℝ)..Y, dens G b Y z
def moment (p : Weights) (G : Fn) (b Y : ℝ) := ∫ z in (0:ℝ)..Y, p.H z / (ζ G b Y z)^2
def den (G : Fn) (b Y : ℝ) := 1 + b*G Y * mass G b Y
def weight (p : Weights) (G : Fn) (b Y k x : ℝ) := b*G Y*(p.H x-k)/(ζ G b Y x)^2

structure Positive (G : Fn) (b Y : ℝ) : Prop where
  cont : ContinuousOn G unit
  hb : 0 ≤ b
  hy : Y ∈ unit
  pos : ∀ x ∈ unit, 0 < G x
  zpos : ∀ x ∈ Icc 0 Y, 0 < ζ G b Y x

lemma H_cont (hp : p.valid g) : ContinuousOn p.H unit :=
  (H_lip hp).choose_spec.continuousOn

lemma H_mono (hp : p.valid g) : MonotoneOn p.H unit := by
  intro x hx y hy hxy
  unfold Weights.H
  rw [← sub_nonneg,intervalIntegral.integral_interval_sub_left
    (subint (W_int hp) le_rfl hy.1 hy.2) (subint (W_int hp) le_rfl hx.1 hx.2)]
  exact intervalIntegral.integral_nonneg hxy fun z hz =>
    (hp.2.2.2.2.2.2.2.2.2.1 z ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩).2.1.1

namespace Positive
variable (s : Positive G b Y)
include s

lemma sub : Icc 0 Y ⊆ unit := Icc_subset_Icc le_rfl s.hy.2

lemma zcont : ContinuousOn (ζ G b Y) (Icc 0 Y) := zeta_cont s.cont b s.hy

lemma dens_cont : ContinuousOn (dens G b Y) (Icc 0 Y) :=
  continuousOn_const.div (s.zcont.pow 2) fun _ hx => (pow_pos (s.zpos _ hx) 2).ne'

lemma den_pos : 0 < den G b Y := by
  have hm : 0 ≤ mass G b Y :=
    intervalIntegral.integral_nonneg s.hy.1 fun _ _ => one_div_nonneg.mpr (sq_nonneg _)
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg s.hb (s.pos Y s.hy).le) hm)

lemma weight_int (hp : p.valid g) (k : ℝ) :
    IntervalIntegrable (weight p G b Y k) volume 0 Y :=
  (continuousOn_const.mul (((H_cont hp).mono s.sub).sub continuousOn_const)
    |>.div (s.zcont.pow 2) (fun _ hx => (pow_pos (s.zpos _ hx) 2).ne')).intervalIntegrable_of_Icc
      s.hy.1

lemma balance (hp : p.valid g) (k : ℝ) :
    p.H Y - k + (∫ y in (0:ℝ)..Y, weight p G b Y k y) =
      (K p G b Y - k) * den G b Y := by
  have hi : IntervalIntegrable (fun y => p.H y / ζ G b Y y ^ 2) volume 0 Y :=
    (((H_cont hp).mono s.sub).div (s.zcont.pow 2)
      (fun _ hx => (pow_pos (s.zpos _ hx) 2).ne')).intervalIntegrable_of_Icc s.hy.1
  have hj := s.dens_cont.intervalIntegrable_of_Icc (μ := volume) s.hy.1
  have he : weight p G b Y k = fun y =>
      b*G Y*(p.H y / ζ G b Y y ^ 2 - k * dens G b Y y) := by
    ext y
    unfold weight dens
    ring
  change _ = ((p.H Y + b*G Y*moment p G b Y)/den G b Y - k)*den G b Y
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi (hj.const_mul k),
    intervalIntegral.integral_const_mul, sub_mul, div_mul_cancel₀ _ s.den_pos.ne']
  unfold moment den mass
  ring

lemma K_between (hp : p.valid g) : K p G b Y ∈ Icc (p.H 0) (p.H Y) := by
  have hm := H_mono hp
  have h0 : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
  have hk := s.balance hp (K p G b Y)
  rw [sub_self,zero_mul] at hk
  constructor
  · by_contra! h
    have H : 0 ≤ ∫ y in (0:ℝ)..Y, weight p G b Y (K p G b Y) y := by
      apply intervalIntegral.integral_nonneg s.hy.1
      intro y hy
      exact div_nonneg (mul_nonneg (mul_nonneg s.hb (s.pos _ s.hy).le)
        (sub_nonneg.mpr (h.le.trans (hm h0 (s.sub hy) hy.1)))) (sq_nonneg _)
    linarith [hm h0 s.hy s.hy.1]
  · by_contra! h
    have H : (∫ y in (0:ℝ)..Y, weight p G b Y (K p G b Y) y) ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg s.hy.1
      intro y hy
      apply neg_nonneg.mpr
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg s.hb (s.pos _ s.hy).le)
        (sub_nonpos.mpr ((hm (s.sub hy) s.hy hy.2).trans h.le))) (sq_nonneg _)
    linarith

lemma ratio_anti (r : Positive L b Y) (hle : ∀ x ∈ unit, L x ≤ G x) :
    AntitoneOn (fun x => ζ L b Y x / ζ G b Y x) (Icc 0 Y) := by
  have diff (x) (hx : x ∈ Icc 0 Y) :
      ζ L b Y x / ζ G b Y x = 1 + (b * ∫ z in x..Y, G z - L z)/ζ G b Y x := by
    have sub : Icc x Y ⊆ unit := Icc_subset_Icc hx.1 s.hy.2
    rw [intervalIntegral.integral_sub ((s.cont.mono sub).intervalIntegrable_of_Icc hx.2)
      ((r.cont.mono sub).intervalIntegrable_of_Icc hx.2)]
    have hz := s.zpos _ hx
    field_simp
    unfold ζ
    ring
  have pos (x) (hx : x ∈ Icc 0 Y) :
      0 ≤ᵐ[volume.restrict (Ioc x Y)] (fun z => G z - L z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact sub_nonneg.mpr (hle _ ⟨hx.1.trans hz.1.le,hz.2.trans s.hy.2⟩)
  intro x hx y hy hxy
  dsimp
  rw [diff x hx, diff y hy]
  have hi := ((s.cont.sub r.cont).mono
    (Icc_subset_Icc hx.1 s.hy.2)).intervalIntegrable_of_Icc (μ := volume) hx.2
  have h := intervalIntegral.integral_mono_interval hxy hy.2 le_rfl (pos x hx) hi
  have h₀ := intervalIntegral.integral_nonneg (μ := volume) hy.2 (fun z hz =>
    sub_nonneg.mpr (hle z ⟨hy.1.trans hz.1,hz.2.trans s.hy.2⟩))
  exact add_le_add_right ((div_le_div_of_nonneg_left (mul_nonneg s.hb h₀)
    (s.zpos _ hx) (zeta_mono s.cont (fun z hz => (s.pos z hz).le) s.hb s.hy hx hy hxy)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h s.hb) (s.zpos _ hx).le)) _

lemma K_le (r : Positive L b Y) (hle : ∀ x ∈ unit, L x ≤ G x) (hp : p.valid g) :
    K p G b Y ≤ K p L b Y := by
  let k := K p L b Y
  obtain ⟨z,hz,hk⟩ := intermediate_value_Icc s.hy.1 ((H_cont hp).mono s.sub) (r.K_between hp)
  let R (x) := (G Y / L Y) * (ζ L b Y x / ζ G b Y x)^2
  have hR : AntitoneOn R (Icc 0 Y) := by
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_pos (r.zpos y hy) (s.zpos y hy)).le (s.ratio_anti r hle hx hy hxy) _)
      (div_pos (s.pos _ s.hy) (r.pos _ s.hy)).le
  have h₁ : 1 ≤ R z := by
    apply le_trans _ (hR hz (right_mem_Icc.mpr s.hy.1) hz.2)
    simp only [R,zeta_end,div_one,one_pow,mul_one]
    exact (one_le_div (r.pos _ s.hy)).mpr (hle _ s.hy)
  have he (x) (hx : x ∈ Icc 0 Y) :
      weight p G b Y k x = R x * weight p L b Y k x := by
    have hl := r.pos _ s.hy
    have hzl := r.zpos x hx
    unfold weight R
    field_simp
  have hi := intervalIntegral.integral_mono_on s.hy.1 (s.weight_int hp k)
    ((r.weight_int hp k).const_mul (R z)) (by
      intro x hx
      rw [he x hx]
      rcases le_total x z with hxz|hzx
      · apply mul_le_mul_of_nonpos_right (hR hx hz hxz)
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg s.hb (r.pos _ s.hy).le)
          (sub_nonpos.mpr ((H_mono hp (s.sub hx) (s.sub hz) hxz).trans_eq hk))) (sq_nonneg _)
      · apply mul_le_mul_of_nonneg_right (hR hz hx hzx)
        exact div_nonneg (mul_nonneg (mul_nonneg s.hb (r.pos _ s.hy).le)
          (sub_nonneg.mpr (hk.ge.trans (H_mono hp (s.sub hz) (s.sub hx) hzx)))) (sq_nonneg _))
  rw [intervalIntegral.integral_const_mul] at hi
  have hb : (K p G b Y - k) * den G b Y ≤ 0 := by
    rw [← s.balance hp k]
    have h := r.balance hp k
    change _ = (k-k)*_ at h
    rw [sub_self,zero_mul] at h
    have ha := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (r.K_between hp).2)
    change 1 * (p.H Y - k) ≤ R z * (p.H Y - k) at ha
    linarith [congrArg (R z * ·) h]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hb s.den_pos)

end Positive

end Sharp.Windows.Single
