module

public import ProphetSecretary.Proofs.Games.WindowPolicyAmount
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Window
open Game Windows
variable {n : ℕ} {A : Windows.System n} {G : Game} {B : ℝ} {a : Fin n ↪ ℕ}

/-! win.tex:123–153 and 186–200. The probability of still waiting
with s units remaining is the product of the individual probabilities
Bᵢ(s). The common clock reaches g at time A.time 1. Thus the rule
earns at least g in running reward as well as g times the expected
maximum amount. -/

theorem elapsed_safe (hr : Clocks.Realizes G A.X a) {w : Sample} {s : ℝ} (hs : 0 ≤ s)
    (hw : stream w = ∅) (u : ℝ)
    (hp : w ∈ rectangle a Finset.univ (fun j => safe A j s)) :
    1-s ≤ elapsed (G.play (rule A a) (u,w)) := by
  refine le_min (sub_le_self _ hs) ?_
  unfold play first
  split
  · rename_i h
    obtain ⟨he,k,hk,hl⟩ := h.exists.choose_spec.1
    change h.exists.choose ∈ G.events w at he
    have hm := (Clocks.events_eq hr w hw).subset he
    obtain ⟨i,hi⟩ := hm
    rw [← hi] at hk hl ⊢
    have hj : i = k := a.injective (Nat.succ.inj hk)
    subst k
    exact hp i (Finset.mem_univ _) hl
  exact (sub_le_self _ hs).trans one_lt_two.le

theorem reach_lower (h : G.bounded B) (hr : Clocks.Realizes G A.X a)
    (ha : A.base) (ht : A.time 1 ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    A.S s ≤ (uniform.prod G.sample).real
      {z | 1-s ≤ elapsed (G.play (rule A a) z)} := by
  have := sample_prob h
  have hp := measurePreserving_snd (μ := uniform) (ν := G.sample)
  have he := rectangle_prob h hr ha Finset.univ (fun i => safe_meas ha i s)
  simp_rw [safe_prob ha ht _ hs] at he
  rw [Windows.System.S,← he,← hp.measureReal_preimage
    (rectangle_meas a Finset.univ (fun i => safe_meas ha i s)).nullMeasurableSet]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hp.quasiMeasurePreserving.ae (Clocks.empty_stream h hr.stream)] with z hz hm
  exact elapsed_safe hr hs hz z.1 hm

theorem duration_lower (h : G.bounded B) (hr : Clocks.Realizes G A.X a)
    (ha : A.base) (ht : A.time 1 ≤ 1) :
    A.g ≤ ∫ z, elapsed (G.play (rule A a) z) ∂uniform.prod G.sample := by
  have := sample_prob h
  have hτ := Clip.elapsed_range h (rule A a)
  have hi := Clip.elapsed_int h (legal h hr ha)
  let f (t : ℝ) := (uniform.prod G.sample).real {z | t ≤ elapsed (G.play (rule A a) z)}
  have hm : Monotone (fun s => f (1-s)) := fun _ _ hle =>
    measureReal_mono (fun _ hx => (sub_le_sub_left hle 1).trans hx)
  obtain ⟨hu,he⟩ := Profile.time_spec ha (y:=1) ⟨zero_le_one,le_rfl⟩
  rw [mul_one] at he
  have hl : A.g ≤ Profile.clock A 1 :=
    he.ge.trans ((Profile.clock_strict ha).monotoneOn hu.1 zero_le_one ht)
  have hv := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) f 1
  rw [sub_self,sub_zero] at hv
  rw [hi.integral_eq_integral_Ioc_meas_le (hτ.mono fun _ hz => hz.1) (hτ.mono fun _ hz => hz.2)]
  refine hl.trans (le_trans ?_ (hv.trans (intervalIntegral.integral_of_le zero_le_one)).le)
  exact intervalIntegral.integral_mono_on zero_le_one
    ((Profile.S_cont ha).intervalIntegrable _ _) hm.intervalIntegrable
    (fun s hs => reach_lower h hr ha ht hs.1)

theorem policy (A : Windows.System n) {G : Game} {B : ℝ} {a : Fin n ↪ ℕ}
    (h : G.bounded B) (hr : Clocks.Realizes G A.X a) (hj : G.J = 1) (h0 : G.bonus = 0)
    (ha : A.base) (ht : A.time 1 ≤ 1) : A.g * G.P ≤ G.V := by
  have hl := legal h hr ha
  refine le_trans ?_ (value_le_V h hl)
  simp only [Game.P,hj,Game.value,Game.score,h0,zero_mul,add_zero,one_mul,mul_add,mul_one]
  rw [integral_add (Clip.integrable_amount h hl) (Clip.elapsed_int h hl),add_comm]
  exact add_le_add (amount_lower h hr ha ht) (duration_lower h hr ha ht)

end Sharp.PS.Window

