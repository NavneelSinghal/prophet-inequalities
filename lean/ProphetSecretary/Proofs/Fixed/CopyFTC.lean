module

public import ProphetSecretary.Proofs.Fixed.CopyTerminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology
namespace Sharp.Fixed.Copy
open Loss
variable {F : Reduction} {φ : Fn} {z t : ℝ}

theorem flip_open (ht : t ∈ Ioo (0:ℝ) 1) : 1-t ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩

theorem ignore_one (w : ℝ) : ∀ᵐ t : ℝ, t ≠ w := by
  simp [ae_iff]

theorem ac_of_deriv {f g : Fn} (hf : ContinuousOn f unit) (hg : ContinuousOn g unit)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (g t) t) :
    AbsolutelyContinuousOnInterval f 0 1 := by
  have hi : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le zero_le_one]
  have hc : AbsolutelyContinuousOnInterval (fun _ => f 0) 0 1 :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  apply ((hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).fun_add hc).congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have hs : Icc (0:ℝ) t ⊆ unit := Icc_subset_Icc le_rfl ht.2
  have hb : ∫ s in (0:ℝ)..t, g s = f t - f 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hf.mono hs)
      (fun s hu => hd s ⟨hu.1,hu.2.trans_le ht.2⟩) (hi.mono_set ?_)
    rwa [uIcc_of_le ht.1,uIcc_of_le zero_le_one]
  exact (sub_eq_iff_eq_add.mp hb.symm).symm

theorem ac_eval {f g : Fn} {a : ℝ} (ha : a ∈ unit)
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hd : ∀ᵐ t : ℝ, t ∈ Ioo a 1 → HasDerivAt f (-g t) t) :
    IntervalIntegrable g volume a 1 ∧ (∫ t in a..1, g t) = f a - f 1 := by
  have hac : AbsolutelyContinuousOnInterval f a 1 := hf.mono (by
    rw [uIcc_of_le ha.2,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha.1 le_rfl)
  have he : ∀ᵐ t : ℝ, t ∈ uIoc a 1 → -deriv f t = g t := by
    rw [uIoc_of_le ha.2]
    filter_upwards [hd,ignore_one 1] with t ht ht' hu
    rw [(ht ⟨hu.1,hu.2.lt_of_ne ht'⟩).deriv,neg_neg]
  constructor
  · exact hac.intervalIntegrable_deriv.neg.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr he)
  · rw [← intervalIntegral.integral_congr_ae (f:=fun t => -deriv f t) he,
      intervalIntegral.integral_neg,hac.integral_deriv_eq_sub,neg_sub]

def spent (F : Reduction) (t : ℝ) := t + (F.d + F.G * F.plan.v (1-t))

def weighted (F : Reduction) (t : ℝ) := (1-t) * (t + (F.d + F.G * F.plan.U (1-t)))

def atClock (F : Reduction) (t : ℝ) := t + (F.d + F.G * pos (F.plan.v (1-t)))

def rate (F : Reduction) (φ p : Fn) (t : ℝ) := F.G * φ (p (1-t)) - 1

theorem spent_deriv (hp : Prices F φ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (spent F) (-rate F φ F.plan.v t) t := by
  have hh : HasDerivAt (fun t => F.plan.v (1-t)) (φ (F.plan.v (1-t)) * -1) t :=
    (hp.used _ (flip_open ht)).comp t ((hasDerivAt_id' t).const_sub 1)
  exact ((hasDerivAt_id' t).fun_add ((hh.const_mul F.G).const_add F.d)).congr_deriv
    (by unfold rate; ring)

theorem weighted_deriv (hp : Prices F φ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (weighted F) (-(1-t) * rate F φ F.plan.U t - atClock F t) t := by
  have hd := (hasDerivAt_id' t).const_sub 1
  have hh : HasDerivAt (fun t => (1-t) * F.plan.U (1-t))
      (((1-t) * φ (F.plan.U (1-t)) + pos (F.plan.v (1-t))) * -1) t :=
    (hp.pending _ (flip_open ht)).comp t hd
  have he : weighted F = fun t => (1-t) * (t+F.d) + F.G * ((1-t)*F.plan.U (1-t)) := by
    funext; unfold weighted; ring
  rw [he]
  apply ((hd.fun_mul ((hasDerivAt_id' t).add_const F.d)).fun_add (hh.const_mul F.G)).congr_deriv
  unfold rate atClock
  ring

theorem flip_cont {p : Fn} (hc : ContinuousOn p unit) :
    ContinuousOn (fun t => p (1-t)) unit :=
  hc.comp (continuousOn_const.sub continuousOn_id) fun _ ht => one_sub_mem ht

theorem rate_cont (hp : Prices F φ) {p : Fn} (hc : ContinuousOn p unit) :
    ContinuousOn (rate F φ p) unit :=
  (continuousOn_const.mul (hp.cont.comp_continuousOn (flip_cont hc))).sub continuousOn_const

theorem spent_ac (hp : Prices F φ) : AbsolutelyContinuousOnInterval (spent F) 0 1 :=
  ac_of_deriv (continuousOn_id.add
    (continuousOn_const.add (continuousOn_const.mul (flip_cont hp.spent_cont))))
    (rate_cont hp hp.spent_cont).neg (fun _ ht => spent_deriv hp ht)

theorem weighted_ac (hp : Prices F φ) : AbsolutelyContinuousOnInterval (weighted F) 0 1 :=
  ac_of_deriv ((continuousOn_const.sub continuousOn_id).mul (continuousOn_id.add
    (continuousOn_const.add (continuousOn_const.mul (flip_cont hp.pending_cont)))))
    ((((continuousOn_const.sub continuousOn_id).neg).mul (rate_cont hp hp.pending_cont)).sub
      (continuousOn_id.add (continuousOn_const.add (continuousOn_const.mul
        ((flip_cont hp.spent_cont).sup continuousOn_const))))) (fun _ ht => weighted_deriv hp ht)

end Sharp.Fixed.Copy
