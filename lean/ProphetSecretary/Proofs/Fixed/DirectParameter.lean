module

public import ProphetSecretary.Proofs.Fixed.DirectCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.DirectCheck
open Loss Rank

namespace Parameter
open intervalIntegral
variable {M K : ℝ} {S : Set ℝ} {f g : Fn}

theorem upper_integral {F : ℝ → ℝ → ℝ} (hS : Convex ℝ S)
    (hi : ∀ t ∈ S, IntervalIntegrable (F t) volume 0 1)
    (hu : ∀ z ∈ unit, Upper M S (fun t => F t z)) :
    Upper M S (fun t => ∫ z in (0:ℝ)..1, F t z) := by
  refine ⟨hS,?_⟩
  intro p hp q hq α β hα hβ he
  have hw := hS hp hq hα hβ he
  simp only [smul_eq_mul] at hw ⊢
  let G := fun t z => F t z - M*t^2/2
  have hg (t : ℝ) (ht : t ∈ S) : IntervalIntegrable (G t) volume 0 1 :=
    (hi t ht).sub intervalIntegrable_const
  have h := integral_mono_on zero_le_one
    (((hg p hp).const_mul α).add ((hg q hq).const_mul β)) (hg _ hw)
    (fun z hz => (hu z hz).2 hp hq hα hβ he)
  rw [integral_add ((hg p hp).const_mul α) ((hg q hq).const_mul β),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  have hg' (t : ℝ) (ht : t ∈ S) :
      (∫ z in (0:ℝ)..1, G t z) = (∫ z in (0:ℝ)..1, F t z) - M*t^2/2 := by
    unfold G
    rw [intervalIntegral.integral_sub (hi t ht) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul]
  rwa [hg' p hp,hg' q hq,hg' _ hw] at h

def base (l a : ℝ) := (1-cplus)*u l a + (affine l a).U 1 - cplus

def scaled (c : Cells) (l a z : ℝ) :=
  base l a + l * lower l a c.D (l*z)

theorem scaled_int (c : Cells) {l a : ℝ} (h : Curve l a) :
    IntervalIntegrable (scaled c l a) volume 0 1 := by
  have h' := (rank_int c h).comp_mul_left (c:=l)
  rw [zero_div, div_self h.rate.ne'] at h'
  exact intervalIntegrable_const.add (h'.const_mul l)

theorem scaled_eq (c : Cells) {l a : ℝ} (h : Curve l a) :
    (∫ z in (0:ℝ)..1, scaled c l a z) = direct l a c.D := by
  have h' := (rank_int c h).comp_mul_left (c:=l)
  rw [zero_div, div_self h.rate.ne'] at h'
  unfold scaled
  rw [integral_add intervalIntegrable_const (h'.const_mul l),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,one_mul,
    intervalIntegral.integral_const_mul,← smul_eq_mul,smul_integral_comp_mul_left,mul_zero,mul_one]
  rfl

/-- Transferring a uniform semiconcavity estimate through the infimum
over marks and then through integration in the rescaled rank. -/
theorem direct_upper (c : Cells) {l a : Fn} (hS : Convex ℝ S)
    (h : ∀ t ∈ S, Curve (l t) (a t))
    (hu : ∀ z ∈ unit, ∀ x ∈ unit, Upper M S
      (fun t => base (l t) (a t) + l t * (value (l t) (a t) (l t*z) x - c.D x))) :
    Upper M S (fun t => direct (l t) (a t) c.D) := by
  suffices hh : Upper M S (fun t => ∫ z in (0:ℝ)..1, scaled c (l t) (a t) z) by
    refine ⟨hS,?_⟩
    intro p hp q hq α β hα hβ he
    have hh' := hh.2 hp hq hα hβ he
    dsimp only at hh' ⊢
    rwa [scaled_eq c (h p hp),scaled_eq c (h q hq),scaled_eq c (h _ (hS hp hq hα hβ he))] at hh'
  refine upper_integral hS (fun t ht => scaled_int c (h t ht)) ?_
  intro z hz
  refine ⟨hS,?_⟩
  intro p hp q hq α β hα hβ he
  have hw := hS hp hq hα hβ he
  simp only [smul_eq_mul,scaled] at hw ⊢
  apply le_sub_iff_add_le.mpr
  rw [← sub_le_iff_le_add',mul_comm (l (α*p+β*q)),← div_le_iff₀ (h _ hw).rate]
  have : Nonempty unit := ⟨⟨0,le_rfl,zero_le_one⟩⟩
  apply le_ciInf
  intro x
  apply (div_le_iff₀ (h _ hw).rate).mpr
  rw [mul_comm _ (l (α*p+β*q)),sub_le_iff_le_add',← le_sub_iff_add_le]
  have hh := (hu z hz x x.2).2 hp hq hα hβ he
  simp only [smul_eq_mul] at hh
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hα)
    (mul_le_mul_of_nonneg_left ?_ hβ)) hh
  · exact sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (lower_entry c _ _ (mul_nonneg (h p hp).rate.le hz.1) x.2) (h p hp).rate.le)) le_rfl
  · exact sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (lower_entry c _ _ (mul_nonneg (h q hq).rate.le hz.1) x.2) (h q hq).rate.le)) le_rfl
end Parameter
end Sharp.Fixed.DirectCheck
