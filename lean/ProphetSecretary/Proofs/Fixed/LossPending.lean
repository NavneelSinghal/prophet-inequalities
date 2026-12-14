module

public import ProphetSecretary.Proofs.Fixed.LossShape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical
namespace Sharp.Fixed.Loss


/-! Before the distinguished clock, survival depends only on elapsed
time and decreases. Its value at s = R/2 is sufficient, since increasing
R − 1/2 to R/2 and using the change of sign give an upper bound. -/

attribute [local instance] uniform_prob
variable {F : Reduction} {i : ℕ} {x y s z : ℝ}

theorem qual_mono (h : F.base) (hr : Regular F) (hi : i ∈ F.labels) (z : ℝ) :
    Monotone (fun t => qual F i (z,t)) := by
  let f := fun t u => if u ≤ t then F.tail i (F.d + F.G*W F (z,u)) else 0
  have hh (t : ℝ) : Integrable (f t) uniform := by
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall ?_)
    · exact (Measurable.ite (measurableSet_le measurable_id measurable_const)
        ((tail_meas h hi).comp (measurable_const.add (measurable_const.mul
          ((W_meas hr).comp (measurable_const.prodMk measurable_id)))))
          measurable_const).aestronglyMeasurable
    · intro u
      unfold f
      split
      · obtain ⟨h0,h1⟩ := tail_mem h hi (W_nonneg h hr (z,u))
        exact norm_le ⟨h0,h1.trans (success_mem h hi).2.le⟩
      · simp
  intro t t' htt'
  apply integral_mono (hh t) (hh t')
  intro u
  unfold f
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact False.elim (h2 (h1.trans htt'))
  · exact measureReal_nonneg
  · exact le_rfl

theorem pending_weight (hz : z ∈ unit) (hs : s ∈ unit) (hzs : z < s) :
    weight F i (z,1-s) = survive F (F.labels \ {i}) (-1,1-s) := by
  have ht : 1-s ≤ F.plan.stop z := by
    unfold Schedule.stop
    split
    · exact sub_le_sub_left hzs.le _
    · exact (one_sub_mem hs).2
  have hh : live F.plan (z,1-s) = 1 := by simp [live,ind,ht]
  rw [weight,hh,one_mul,survive,survive]
  apply tprod_congr
  intro j
  congr 1
  unfold qual
  apply integral_congr_ae
  filter_upwards [uniform_mem] with u hu
  by_cases hu' : u ≤ 1-s
  · have h1 : u < 1-z := by linarith
    have h2 : u < 1 - -1 := by linarith [hz.1]
    simp only [W_eq hu,Schedule.W,h1,h2,↓reduceIte]
  · simp [hu']

theorem pending_survival (h : F.base) (hr : Regular F) (i : ℕ) :
    Monotone (fun s => survive F (F.labels \ {i}) (-1,1-s)) := by
  have hf : F.labels.Finite := h.2.2.1.subset fun _ hj => hj.1
  let := (show (F.labels \ {i}).Finite from hf.sdiff).fintype
  intro u v huv
  simp only [survive,tprod_fintype]
  exact Finset.prod_le_prod₀ (fun j _ => sub_nonneg.mpr (qual_mem h hr j.2.1 _).2)
    fun j _ => sub_le_sub_left (qual_mono h hr j.2.1 _ (sub_le_sub_left huv _)) _

theorem error_nonpos (h : F.base) (hr : Regular F) (i : ℕ) (hyx : y ≤ x) (a : Pair)
    (hb : duration F a x - duration F a y ≤ 1/2) : error F i x y a ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (weight_mem h hr i a).1
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb)
      (sub_nonneg.mpr (max_le_max (sub_le_sub hyx le_rfl) le_rfl)))

private theorem idle (hw : x ≤ W F (z,1-s)) (hyx : y ≤ x) (i : ℕ) :
    error F i x y (z,1-s) = 0 := by
  simp [error,pos,max_eq_right (sub_nonpos.mpr hw),max_eq_right (sub_nonpos.mpr (hyx.trans hw))]

def before (F : Reduction) (x C s : ℝ) :=
  if s ≤ F.plan.r x then C * ((F.plan.r x/2 - s) * (x - F.plan.U s)) else 0

theorem before_bound (h : F.base) (hr : Regular F) (hp : Shape F) (i : ℕ) (hyx : y ≤ x) :
    ∃ C ∈ unit, ∀ z ∈ unit, ∀ s ∈ unit, z < s → error F i x y (z,1-s) ≤ before F x C s := by
  let R := F.plan.r x
  let r := F.plan.r y
  let S := fun u => survive F (F.labels \ {i}) (-1,1-u)
  have hR : R ∈ unit := r_mem F x
  have hu {s z : ℝ} (hs : s ∈ unit) (hzs : z < s) :
      W F (z,1-s) = F.plan.U s := by
    simp [W_eq (one_sub_mem hs),Schedule.W,hzs]
  have hb {s z : ℝ} (hs : s ∈ unit) (hzs : z < s) (hx : F.plan.U s < x) :
      duration F (z,1-s) x = R-s := by
    rw [pending_time _ _ hs hzs]
    unfold R
    rw [Schedule.r,cut_hi hp.mono hs hx,add_sub_cancel_left]
  by_cases hsmall : R-r ≤ 1/2
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,fun z _ s hs hzs => ?_⟩
    have h0 : before F x 0 s = 0 := by simp [before]
    rw [h0]
    by_cases hx : F.plan.U s < x
    · apply error_nonpos h hr i hyx
      rw [hb hs hzs hx]
      have hlow : r-s ≤ duration F (z,1-s) y := (duration_lower hp hs z y).1
      linarith
    · exact (idle (by rw [hu hs hzs]; exact le_of_not_gt hx) hyx i).le
  refine ⟨S (R/2),survive_mem h hr sdiff_subset _,fun z hz s hs hzs => ?_⟩
  have hR1 := hR.2
  have hR0 : 0 < R := by
    have hh : 0 ≤ r := (r_mem F y).1
    linarith
  have hxR : F.plan.U R ≤ x := r_value hp hR0
  by_cases hsR : s ≤ R
  · rw [before,ite_eq_left hsR]
    have hx : F.plan.U s ≤ x := (hp.mono hs hR hsR).trans hxR
    have hu0 := sub_nonneg.mpr hx
    by_cases hxr : x ≤ F.plan.U s
    · rw [idle (by rwa [hu hs hzs]) hyx i]
      have he : x - F.plan.U s = 0 := sub_eq_zero.mpr (le_antisymm hxr hx)
      simp [he]
    have hx' := lt_of_not_ge hxr
    have hd : duration F (z,1-s) x - duration F (z,1-s) y - 1/2 ≤ R/2-s := by
      rw [hb hs hzs hx']
      linarith [(duration_mem F (z,1-s) y).1]
    rw [error,pending_weight hz hs hzs,hu hs hzs,
      show pos (x-F.plan.U s) = x-F.plan.U s from max_eq_left hu0]
    have hδ : 0 ≤ x - F.plan.U s - pos (y-F.plan.U s) :=
      sub_nonneg.mpr (max_le (sub_le_sub hyx le_rfl) hu0)
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hδ)
      (survive_mem h hr sdiff_subset _).1)
    rcases le_total s (R/2) with hle | hge
    · apply mul_le_mul (pending_survival h hr i hle) _ (mul_nonneg (sub_nonneg.mpr hle) hδ)
        (survive_mem h hr sdiff_subset _).1
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (le_max_right _ _)) (sub_nonneg.mpr hle)
    · have hzero : pos (y-F.plan.U s) = 0 := by
        apply max_eq_right
        apply sub_nonpos.mpr
        by_contra! h'
        have hr' : s ≤ r := r_bound hs hp h'
        linarith
      rw [hzero,sub_zero]
      exact mul_le_mul_of_nonpos_right (pending_survival h hr i hge)
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge) hu0)
  · have hx : x ≤ F.plan.U s := le_of_not_gt fun h' => hsR (r_bound hs hp h')
    rw [idle (by rwa [hu hs hzs]) hyx i,before,ite_eq_right hsR]


end Sharp.Fixed.Loss
