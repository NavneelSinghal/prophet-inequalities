module

public import ProphetSecretary.Proofs.Fixed.RaisedCheckLengths
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed.RaisedCheck
open Loss
variable {l a z G d B x k s : ℝ} {ν : Law} {p : Schedule} {φ : Fn}


attribute [local instance] uniform_prob
abbrev Term := Pair × ℝ → ℝ

/-- An integrand in the two clocks and the applicable threshold. -/
def eval (p : Schedule) (f : Term) (w : Pair) :=
  live p w * f (w,p.W w.1 w.2)

private theorem eval_int (hu : ContinuousOn p.U unit) (hv : ContinuousOn p.v unit)
    {f : Term} (hf : Continuous f) : Integrable (eval p f) timeLaw := by
  have int {g : Fn} (hg : ContinuousOn g unit) :
      Integrable (fun w : Pair => f (w,g (1-w.2))) timeLaw := by
    have hc : ContinuousOn (fun w : Pair => f (w,g (1-w.2))) (unit ×ˢ unit) :=
      hf.comp_continuousOn (continuousOn_id.prodMk
        (hg.comp (continuousOn_const.sub continuous_snd.continuousOn)
          (fun w hw => ⟨sub_nonneg.mpr hw.2.2,sub_le_self _ hw.2.1⟩)))
    unfold timeLaw uniform
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (fun _ hw => ⟨Ioc_subset_Icc_self hw.1,Ioc_subset_Icc_self hw.2⟩)
  have he : MeasurableSet {w : Pair | w.2 < 1-w.1} :=
    measurableSet_lt measurable_snd (measurable_const.sub measurable_fst)
  have hl : MeasurableSet {w : Pair | w.2 ≤ p.stop w.1} :=
    measurableSet_le measurable_snd ((stop_meas p).comp measurable_fst)
  refine ((((int hu).indicator he).add ((int hv).indicator he.compl)).indicator hl).congr ?_
  filter_upwards with w
  by_cases hs : w.2 ≤ p.stop w.1 <;> by_cases ht : w.2 < 1-w.1 <;>
    simp [eval,live,ind,hs,Schedule.W,ht,Set.indicator]

def multiplier (l k b : ℝ) :=
  let θ := 1/2+k/12
  θ-b+(1-exp (k-l))*pos (b-θ)

private theorem mult_anti (hk : k ≤ l) : Antitone (multiplier l k) := by
  intro b d h
  have he : 1-exp (k-l) ∈ unit := ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (sub_nonpos.mpr hk)),
    sub_le_self _ (exp_pos _).le⟩
  have hh : pos (d-(1/2+k/12)) - pos (b-(1/2+k/12)) ≤ d-b := by
    unfold pos
    cases le_total 0 (d-(1/2+k/12)) with
    | inl hd => rw [max_eq_left hd]; linarith [le_max_left (b-(1/2+k/12)) (0:ℝ)]
    | inr hd => rw [max_eq_right hd]; linarith [le_max_right (b-(1/2+k/12)) (0:ℝ)]
  unfold multiplier
  linarith only [mul_le_mul_of_nonneg_left hh he.1,
    mul_le_of_le_one_left (sub_nonneg.mpr h) he.2]

def loss (p : Schedule) (l k x : ℝ) (w : Pair × ℝ) :=
  pos (x-w.2) * multiplier l k (earlier (p.r x) (p.h x) w.1.1 w.1.2)

def envelope (c : Cell) (l k : ℝ) (w : Pair × ℝ) :=
  let b := earlier c.r c.h w.1.1 w.1.2
  (1/2+k/12)*pos (c.hi-w.2) - b*pos (c.lo-w.2) +
    (1-exp (k-l))*(pos (b-1/2)*pos (c.hi-w.2))

private theorem estimate {b w : ℝ} {c : Cell} (hb : 0 ≤ b)
    (hk : k ∈ Ioc 0 l) (hx : x ∈ Icc c.lo c.hi) :
    pos (x-w) * multiplier l k b ≤
      (1/2+k/12)*pos (c.hi-w) - b*pos (c.lo-w) +
        (1-exp (k-l))*(pos (b-1/2)*pos (c.hi-w)) := by
  have he : 0 ≤ 1-exp (k-l) := sub_nonneg.mpr (exp_le_one_iff.mpr (sub_nonpos.mpr hk.2))
  have hl : pos (c.lo-w) ≤ pos (x-w) := max_le_max (sub_le_sub hx.1 le_rfl) le_rfl
  have hu : pos (x-w) ≤ pos (c.hi-w) := max_le_max (sub_le_sub hx.2 le_rfl) le_rfl
  have ht : 1/2 ≤ 1/2+k/12 := by linarith [hk.1]
  have hh : pos (b-(1/2+k/12)) ≤ pos (b-1/2) :=
    max_le_max (sub_le_sub_left ht _) le_rfl
  unfold multiplier
  linarith only [mul_le_mul_of_nonneg_left hl hb,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 1/2+k/12 by linarith [hk.1]),
    mul_le_mul_of_nonneg_left (mul_le_mul hh hu (le_max_right _ _) (le_max_right _ _)) he]

variable {c : Cell}
private theorem point (h : Data l a z p φ) (hz : reference l a z) (ha : 1/2 ≤ a)
    (hk : k ∈ Ioc 0 l) (hc : c.Valid l a z) (hx : x ∈ Icc c.lo c.hi)
    (w : Pair) (ht : w.2 ∈ unit) :
    eval p (loss p l k x) w ≤ eval (affine l a) (envelope c l k) w := by
  let s := 1-w.2
  let b := earlier c.r c.h w.1 w.2
  let f := affine l a
  have hs : s ∈ unit := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hb : 0 ≤ b := le_max_right _ _
  have he : live p w = live f w := by simp [live,Schedule.stop,h.cutoff,f,affine]
  unfold eval
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (ind_mem _).1
  obtain ⟨hr,hh,_⟩ := h.lengths c hc hx.1
  have hm : b ≤ earlier (p.r x) (p.h x) w.1 w.2 :=
    max_le_max (sub_le_sub (max_le_max hr (min_le_min hh le_rfl)) le_rfl) le_rfl
  refine (mul_le_mul_of_nonneg_left (mult_anti hk.2 hm)
    (show 0 ≤ pos (x-p.W w.1 w.2) from le_max_right _ _)).trans ?_
  refine le_trans ?_ (estimate (w:=f.W w.1 w.2) hb hk hx)
  rcases le_total b (1/2+k/12) with hle|hgt
  · have hm' : 0 ≤ multiplier l k b := add_nonneg (sub_nonneg.mpr hle)
      (mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (sub_nonpos.mpr hk.2))) (le_max_right _ _))
    apply mul_le_mul_of_nonneg_right _ hm'
    apply max_le_max _ le_rfl
    apply sub_le_sub_left
    unfold Schedule.W
    split
    · exact h.affine_U hs
    · exact h.affine_v hs
  · have hu : b ≤ w.2 := max_le (by
      have hh' := max_le hc.rmem.2 ((min_le_left c.h w.1).trans hc.hmem.2)
      linarith only [hh']) ht.1
    have hh' : s < f.r z := by
      have : a ≤ f.r z := hz.2.2.1
      unfold s
      linarith only [hk.1,hgt,hu,ha,this]
    have hq : f.U s ≤ z := le_of_not_gt fun h' =>
      hh'.not_ge (cut_lo h.affine_bellman.mono hs h'.le)
    have hw : p.W w.1 w.2 = f.W w.1 w.2 := by
      unfold Schedule.W
      split
      · exact h.eq_U hs hq
      · exact h.eq_v hs ((h.affine_bellman.order _ hs).trans hq)
    rw [hw]

def debit (c : Cell) (l a k : ℝ) :=
  (∫ w, eval (affine l a) (envelope c l k) w ∂timeLaw) +
    (if 1/2 ≤ c.r then 0 else (1/2+k/12)*(l/120))

theorem loss_bound (h : Data l a z p φ) (hz : reference l a z) (ha : 1/2 ≤ a)
    (hk : k ∈ Ioc 0 l) (hc : c.Valid l a z) (hx : x ∈ Icc c.lo c.hi) :
    p.L l k x + p.pair l 1 x ≤ debit c l a k := by
  have hi := eval_int h.cont h.spent_cont
    (f:=loss p l k x) (by unfold loss earlier multiplier pos; fun_prop)
  have hj := eval_int h.affine_bellman.cont
    (fun s _ => (Linear.v_deriv h.rate a s).continuousAt.continuousWithinAt)
    (f:=envelope c l k) (by unfold envelope earlier pos; fun_prop)
  have he : p.L l k x = ∫ w, eval p (loss p l k x) w ∂timeLaw := by
    have h0 := average_eq (p:=p) (f:=fun u t => loss p l k x ((u,t),p.W u t))
      hi (fun _ _ _ => rfl)
    rw [← h0]
    unfold Schedule.L Schedule.average
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le zero_le_one]
    intro u hu
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (stop_mem p hu).1]
    intro t ht
    have ht' : t ∈ unit := ⟨ht.1,ht.2.trans (stop_mem p hu).2⟩
    dsimp only
    rw [duration h.mono h.spent h.order x hu ht']
    rfl
  rw [he]
  apply add_le_add
  · apply integral_mono_ae hi hj
    unfold timeLaw uniform
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with w hw
    exact point h hz ha hk hc hx w (Ioc_subset_Icc_self hw.2)
  · obtain ⟨hr,_,hh⟩ := h.lengths c hc hx.1
    unfold Schedule.pair
    rw [h.cutoff,show pos (1/2-p.h x) = 0 from max_eq_right (sub_nonpos.mpr (ha.trans hh)),
      show pos (1/2-a) = 0 from max_eq_right (sub_nonpos.mpr ha)]
    split_ifs with hp hr' hr'
    · exact le_rfl
    · exact mul_nonneg (by linarith [hk.1]) (div_nonneg h.rate.le (by norm_num))
    · exact False.elim (hp (hr'.trans hr))
    · linarith only [mul_nonneg hk.1.le h.rate.le]

end Sharp.Fixed.RaisedCheck
