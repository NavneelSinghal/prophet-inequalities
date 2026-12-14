module

public import ProphetSecretary.Proofs.Windows.StripKernelMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Real
open scoped Topology
namespace Sharp.Windows.StripDP.Kernel
open Single

variable {G F : Fn} {b hi lo x y : ℝ}

/-! Each pair of estimates is given before the common vertical displacement.
The two displacements for the reciprocal moments use the same r and v at
every probability in the strip. Only the displacement of the H moment
depends on the two endpoint estimates for that probability. -/

variable {a : Test} {r v : ℝ} {R H A C T : Ends}
open Flow

def errorT (lo hi r v : ℝ) :=
  r*(1+2*r*bound₃ hi v)*(hi-lo)^2/8

def errorA (lo hi r v : ℝ) :=
  2*r*(1+3*r*bound₄ hi v)*(hi-lo)^2/8

def interpolate (G : Fn) (lo hi r v : ℝ) (R H A C T : Ends) : Band :=
  let e := (C.last-C.first)*shift G lo hi
  ⟨R,H,⟨A.first-errorA lo hi r v,A.last-errorA lo hi r v⟩,
    ⟨C.first+e,C.last+e⟩,⟨T.first-errorT lo hi r v,T.last-errorT lo hi r v⟩⟩

private theorem displaced {z x y e : ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    (hx : A.first ≤ x) (hy : A.last ≤ y) :
    line z (A.first-e) (A.last-e) ≤ line z x y-e := by
  have hh := line_le hz hx hy
  unfold line at hh ⊢
  linarith only [hh]

theorem Bracket.of_bounds (ha : Setup a) (hp : Positive a.p.L b hi)
    (hd : AntitoneOn a.p.L unit) (hl : 0 ≤ lo) (hw : lo < hi)
    (hr : b*a.p.L lo ≤ r) (hv : 1/ζ a.p.L b hi 0 ≤ v)
    (hR : ∀ z ∈ Icc (0:ℝ) 1, 1/a.p.L (line z lo hi) ≤ R.eval z)
    (hH : ∀ z ∈ Icc (0:ℝ) 1, a.p.H (line z lo hi) ≤ H.eval z)
    (h₀ : T.first ≤ theta a b lo ∧ A.first ≤ mass a.p.L b lo ∧
      moment a.p a.p.L b lo ≤ C.first)
    (h₁ : T.last ≤ theta a b hi ∧ A.last ≤ mass a.p.L b hi ∧
      moment a.p a.p.L b hi ≤ C.last)
    (hC : C.first ≤ C.last) :
    Bracket a b lo hi (interpolate a.p.L lo hi r v R H A C T) := by
  obtain ⟨hB,hE⟩ := upper hp hd (hl.trans_lt hw) hv
  have hx : lo ∈ Icc 0 hi := ⟨hl,hw.le⟩
  have hn : ∀ u ∈ unit, 0 ≤ a.p.H u := by
    intro u hu
    have hh := H_mono ha.hp (show (0:ℝ) ∈ unit from ⟨le_rfl,zero_le_one⟩) hu hu.1
    simpa [Weights.H] using hh
  refine ⟨hl,hw,fun z hz => ⟨hR z hz,hH z hz,?_,?_⟩,?_⟩
  · have hh := lower_chord hp (k:=2) hd hx hr hE hz
    have he : curve 2 r (bound₄ hi v)*(hi-lo)^2/8 = errorA lo hi r v := by
      unfold curve errorA; norm_num
    rw [he] at hh
    exact (displaced hz h₀.2.1 h₁.2.1).trans hh
  · refine (upper_chord hp hd (H_cont ha.hp) (H_mono ha.hp) hn hl hw
      h₀.2.2 h₁.2.2 hC hz).trans_eq ?_
    simp only [interpolate,Ends.eval,line]
    ring
  · intro z hz
    have hh := lower_chord hp (k:=1) hd hx hr hB hz
    have he : curve 1 r (bound₃ hi v)*(hi-lo)^2/8 = errorT lo hi r v := by
      unfold curve errorT; norm_num
    rw [he] at hh
    have hj : J a.p.L (fun _ => 1) b 1 = theta a b := by
      ext t; simp only [J,theta,pow_one]
    rw [hj] at hh
    exact (displaced hz h₀.1 h₁.1).trans hh

/-- The probability at the right edge supplies both common bounds. -/
theorem right_constants {c : ℝ} (hp : Positive G c hi) (hbc : b ≤ c)
    (hl : lo ∈ Icc 0 hi) :
    b*G lo ≤ c*G lo ∧ 1/ζ G b hi 0 ≤ 1/ζ G c hi 0 := by
  refine ⟨mul_le_mul_of_nonneg_right hbc (hp.pos _ (hp.sub hl)).le,
    one_div_le_one_div_of_le (hp.zpos _ (left_mem_Icc.mpr hp.hy.1)) ?_⟩
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hbc
    (intervalIntegral.integral_nonneg hp.hy.1 (fun _ hu => (hp.pos _ (hp.sub hu)).le))) _

end Sharp.Windows.StripDP.Kernel

