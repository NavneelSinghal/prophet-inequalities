module

public import ProphetSecretary.Proofs.Prices.OrdinaryZRatio
public import ProphetSecretary.Proofs.Prices.EarlyMean
public import ProphetSecretary.Proofs.Games.MassBefore
public import ProphetSecretary.Proofs.Games.MassLimits
import Mathlib.Tactic.Linarith

/-! Apply the conditional ratio to every active interval and pass to
the contact trials, ran.tex:960–999. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices
open PS PS.Flow
variable {E : Normal} {j n : ℕ}

namespace OrdinaryZ

private theorem cut_match (h : E.valid) (hn : Cut.cutoff n < E.a)
    {A : State} (ha : (A:Set ℕ) ⊆ (Cut.cut E.G n).active) (h₀ : 0 ∉ A) :
    Match { E with G := Cut.cut E.G n } E A := by
  have ht : (A:Set ℕ) ⊆ E.ordinary.active := by
    intro i hi
    refine ⟨(ha hi).1,fun he => ?_⟩
    have hu : i = 0 := Nat.succ.inj he
    exact h₀ (hu ▸ hi)
  refine ⟨ht,ha,rfl,rfl,rfl,?_,?_⟩
  · exact Measure.restrict_eq_self_of_ae_mem ((Conditional.marks h).mono
      fun _ hy => hn.trans_le hy)
  · intro i hi
    change (E.G.law i).map (Cut.rnd n) = E.G.law i
    refine Eq.trans (Measure.map_congr (g := id) ?_) Measure.map_id
    filter_upwards [(Conditional.labels h i (ht hi)).2] with x hx
    rcases hx with rfl|hx
    · simp [Cut.rnd,(Cut.cutoff_pos n).not_gt]
    · simp [Cut.rnd,hn.trans_le (show E.a ≤ x from hx)]

theorem after_ratio (h : E.valid) (hb : E.d < top E) (hj : j ∈ E.ordinary.indices) :
    (data E).Z * Mass.after E j ≤ E.G.A j E.a := by
  refine after_limit h hj ?_
  have ha := (Area.d_pos h).trans (Area.d_lt h)
  filter_upwards [Cut.cutoff_tendsto.eventually (gt_mem_nhds ha),
    eventually_ge_atTop 1] with n hn hn' _
  let F : Normal := { E with G := Cut.cut E.G n }
  have hf : regular F.G E.G.V :=
    ⟨Cut.bounded (Area.bound h) n,h.1.1.2.1,h.1.2.1,Cut.positive (Area.bound h) n⟩
  have hs : (F.G.without j).active ⊆ F.G.active := fun _ hi => hi.1
  have hfin : (F.G.without j).active.Finite := (Cut.finite E.G n).subset hs
  let S := hfin.toFinset
  have he : (S : Set ℕ) = (F.G.without j).active := hfin.coe_toFinset
  have hS : (S : Set ℕ) ⊆ F.G.active := he.subset.trans hs
  have h₀ : 0 ∈ S := hfin.mem_toFinset.mpr ⟨⟨Area.active h,hn'⟩,(Contact.index hj).2⟩
  change _ * Mass.after F j ≤ F.G.A j F.a
  rw [← sub_nonneg,← full_value hf he h₀]
  apply whole_nonneg hf hS
  intro A hA hz ξ hξ
  exact single_ratio h hb hf (cut_match h hn ((Finset.coe_subset.mpr hA).trans hS) hz) hz hξ

end OrdinaryZ

namespace Ordinary

/-- The second inequality of Data.trials, equation ran:18. -/
theorem trial_Z (h : E.valid) (hb : E.d < top E) :
    let u := data E
    u.g*u.p*u.q*(u.Z-(u.a-u.d)) ≤ 2*u.Z*pos (u.a-u.db)^2 := by
  intro u
  change c * E.p * (data E).q * ((data E).Z - (E.a-E.d)) ≤
    2 * (data E).Z * pos (E.a - (data E).db)^2
  rw [Area.q_eq h,Early.db_eq h hb]
  have hz := Conditional.Z_nonneg h
  rcases le_total (data E).Z (E.a-E.d) with hle|hge
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg Area.c_pos.le measureReal_nonneg) (Area.q_range h).1.le)
      (sub_nonpos.mpr hle)).trans (mul_nonneg (mul_nonneg (by norm_num) hz) (sq_nonneg _))
  obtain ⟨J,q,α,R,hl⟩ := Mass.limits h
  have ha := le_of_tendsto_of_tendsto' (hl.after_lim.const_mul (data E).Z) hl.a_lim
    (fun n => OrdinaryZ.after_ratio h hb (hl.index n))
  have hr := le_of_tendsto_of_tendsto'
    (hl.r_lim.sub_const (2*pos (E.a - ∫ y, y ∂E.D)^2)) hl.after_lim
    (fun n => Mass.before_mean h (hl.index n))
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl.q_mem.1 (mul_nonneg Area.c_pos.le
      (show 0 ≤ E.p from measureReal_nonneg))) (sub_nonneg.mpr hge)) ?_
  linarith only [ha,mul_le_mul_of_nonneg_left hr hz]

end Ordinary
end Sharp.Prices
