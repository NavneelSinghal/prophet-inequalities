module

public import ProphetSecretary.Proofs.Prices.AreaBounds
public import ProphetSecretary.Proofs.Prices.AreaLip
public import ProphetSecretary.Proofs.Prices.AreaStrict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The area under the distinguished label's acceptance curve.
The price slope gives a triangle of height m and base T₀*m. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices

namespace Area
variable {E : Normal}

theorem r_bounds (h : E.valid) (hb : E.d < top E) (hm : E.Mo < 1) :
    (data E).r ∈ Ioc 0 (data E).w := by
  constructor
  · have he := sub_pos.mpr (strict_R h hb hb le_rfl hm)
    rw [mass h hb] at he
    exact pos_of_mul_pos_right he c_pos.le
  · rw [Data.w,q_eq h]
    exact sub_le_sub (F_le h _) le_rfl

theorem support_gap (h : E.valid) (hb : E.d < top E) (hm : E.Mo < 1) :
    ∃ ζ > 0, ∀ x > E.d, supports E.D x → E.a+ζ ≤ x := by
  have hn : E.a ∈ (E.D.support)ᶜ := by
    intro he
    have hs := PS.Cal.support_iff.mpr he
    have ht := strict_R h hb (d_lt h) (a_le h hb (top_support h)) hm
    exact ht.ne ((R_d h).trans (R_low h ((d_pos h).trans (d_lt h)) le_rfl hs).symm)
  obtain ⟨ζ,hζ,hball⟩ := Metric.isOpen_iff.mp
    (Measure.isClosed_support (μ := E.D)).isOpen_compl E.a hn
  refine ⟨ζ,hζ,fun x hx hs => ?_⟩
  have hh : ζ ≤ dist x E.a := le_of_not_gt (fun hl =>
    hball (Metric.mem_ball.mpr hl) (PS.Cal.support_iff.mp hs))
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (a_le h hx hs))] at hh
  linarith only [hh]

theorem area_lower (h : E.valid) (hb : E.d < top E) :
    T₀ E.rate * (data E).m^2/2 ≤ (data E).I := by
  let T := T₀ E.rate
  let R (x : ℝ) := E.G.R 1 x - E.G.R 1 E.d
  let b := top E
  let l := b - T * R b
  have hT : 0 < T := Movement.T₀_pos _
  have hn (x : ℝ) (hx : E.d ≤ x) : 0 ≤ R x := sub_nonneg.mpr (R_mono h hx)
  have hl : E.d ≤ l := le_sub_comm.mpr (lip_R h (d_pos h).le hb.le)
  have hu : l ≤ b := sub_le_self _ (mul_nonneg hT.le (hn b hb.le))
  have hi {x y : ℝ} : IntervalIntegrable R volume x y :=
    (R_mono h).intervalIntegrable.sub intervalIntegrable_const
  have hi₀ : 0 ≤ ∫ x in E.d..l, R x :=
    intervalIntegral.integral_nonneg hl fun x hx => hn x hx.1
  have hi₁ : (∫ x in l..b, x-l) ≤ ∫ x in l..b, T*R x := by
    refine intervalIntegral.integral_mono_on hu ((continuous_id.sub continuous_const).intervalIntegrable _ _)
      (hi.const_mul T) ?_
    intro x hx
    have he := lip_R h ((d_pos h).le.trans (hl.trans hx.1)) hx.2
    unfold l R T
    linarith only [he]
  rw [intervalIntegral.integral_sub (f := fun x : ℝ => x) (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at hi₁
  rw [← mass h hb]
  change T * R b ^ 2 / 2 ≤ ∫ x in E.d..b, R x
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := l) hi hi]
  apply le_add_of_nonneg_of_le hi₀
  apply le_of_mul_le_mul_left _ hT
  exact le_trans (by unfold l; exact le_of_eq (by ring)) hi₁

end Area

open Area in
theorem area_verified (E : Normal) (h : E.valid) (hb : E.d < top E)
    (hq : 0.52205 < E.q) (hv : E.G.V < 1.93) :
    let u := data E
    u.r ∈ Ioc 0 u.w ∧ E.G.R 1 u.b - E.G.R 1 u.d = u.m ∧
    u.I = c * (∫ ω, (u.b-E.O ω) * ind (E.O ω ∈ Ioc 0 u.b) ∂E.ordinary.sample) ∧
    u.I ∈ Icc (T₀ E.rate * u.m^2/2) (u.m*(u.b-u.a)) ∧
    (∃ ζ > 0, ∀ x > E.d, supports E.D x → E.a+ζ ≤ x) ∧ c*E.q ≤ E.d ∧
    u.V ≤ c*(1+(1-u.z)*u.b)/(1-c*u.z) ∧
    E.Mo ∈ Icc (u.w*u.a) (u.z*u.V+u.r*u.b-u.I/c) := by
  have hm := Mo_lt h hq hv
  refine ⟨r_bounds h hb hm,mass h hb,area_weighted h hb,⟨area_lower h hb,area_upper h hb⟩,
    support_gap h hb hm,(R_d h).symm.le.trans (R_le h (d_pos h).le),V_upper h,?_,Mo_upper h⟩
  rw [Data.w,q_eq h]
  exact (Mo_bounds h).1

end Sharp.Prices
