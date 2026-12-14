module

public import ProphetSecretary.Proofs.Windows.StripKernelBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Y bracket and the prefix maximum carried from earlier time
blocks. The carry needs only the new left anchor, not all the way to
the current right anchor. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Sharp.Windows.StripDP.Kernel
open Single

variable {a : Test} {i j : ℕ} {Y y b x t time lo hi k s z : ℝ} {w : Band}

def theta (a : Test) (b Y : ℝ) := ∫ u in (0:ℝ)..Y, 1/ζ a.p.L b Y u

theorem theta_mono (hp : Positive a.p.L b Y) (hy : y ∈ Icc 0 Y) :
    theta a b y ≤ theta a b Y := by
  have huy := hp.sub hy
  have he (z : ℝ) (hz : z ∈ Icc 0 y) : ζ a.p.L b Y z ≤ ζ a.p.L b y z := by
    refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hp.hb) _
    have hi := (hp.cont.mono (Icc_subset_Icc hz.1 hp.hy.2)).intervalIntegrable_of_Icc
      (μ := volume) (hz.2.trans hy.2)
    exact intervalIntegral.integral_mono_interval le_rfl hz.2 hy.2
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hm =>
        (hp.pos _ ⟨hz.1.trans hm.1.le,hm.2.trans hp.hy.2⟩).le) hi
  have hsub : Icc 0 y ⊆ Icc 0 Y := Icc_subset_Icc le_rfl hy.2
  have full : IntervalIntegrable (fun z => 1/ζ a.p.L b Y z) volume 0 Y :=
    (continuousOn_const.div hp.zcont
      (fun z hz => (hp.zpos z hz).ne')).intervalIntegrable_of_Icc hp.hy.1
  have h₁ : IntervalIntegrable (fun z => 1/ζ a.p.L b y z) volume 0 y :=
    (continuousOn_const.div (zeta_cont hp.cont _ huy)
      (fun z hz => ((hp.zpos z (hsub hz)).trans_le (he z hz)).ne')).intervalIntegrable_of_Icc hy.1
  have h₂ : IntervalIntegrable (fun z => 1/ζ a.p.L b Y z) volume 0 y :=
    (continuousOn_const.div (hp.zcont.mono hsub)
      (fun z hz => (hp.zpos z (hsub hz)).ne')).intervalIntegrable_of_Icc hy.1
  refine le_trans (intervalIntegral.integral_mono_on hy.1 h₁ h₂
    fun z hz => one_div_le_one_div_of_le (hp.zpos z (hsub hz)) (he z hz)) ?_
  exact intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hz =>
      one_div_nonneg.mpr (hp.zpos _ (Ioc_subset_Icc_self hz)).le) full

theorem right_anchor (hp : Positive a.p.L b Y) (ht : theta a b Y ≤ time)
    (hr : 0 ≤ hi) (hend : 1 ≤ hi ∨ time < theta a b hi) : Y ≤ hi := by
  rcases hend with h|h
  · exact hp.hy.2.trans h
  exact le_of_not_gt fun hlt => h.not_ge ((theta_mono hp ⟨hr,hlt.le⟩).trans ht)

/-- A bound for the part of the Y range already visited. Positivity is
enough here, without the more restrictive current time constraint. -/
def Carry (a : Test) (b x lo k : ℝ) : Prop :=
  ∀ y ≤ lo, Positive a.p.L b y → x*K a.p a.p.L b y ≤ k

theorem Carry.zero (a : Test) (b x : ℝ) (hk : 0 ≤ k) : Carry a b x 0 k := by
  intro y hy hp
  obtain rfl := hy.antisymm hp.hy.1
  simpa [K,Weights.H] using hk

/-- Inputs from the affine chord estimates. The lower time estimate holds
on the entire bracket, even between the two successive left anchors. -/
structure Bracket (a : Test) (b lo hi : ℝ) (w : Band) : Prop where
  left : 0 ≤ lo
  width : lo < hi
  at_line : ∀ z ∈ Icc (0:ℝ) 1, w.At a b (line z lo hi) z
  time : ∀ z ∈ Icc (0:ℝ) 1, w.T.eval z ≤ theta a b (line z lo hi)

theorem Bracket.coord (h : Bracket a b lo hi w) (hz : z ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc lo (line z lo hi)) :
    ∃ u ∈ Icc (0:ℝ) 1, u ≤ z ∧ y = line u lo hi := by
  have hp := sub_pos.mpr h.width
  have hu : (y-lo)/(hi-lo) ≤ z := by
    rw [div_le_iff₀ hp]
    have := hy.2
    unfold line at this
    linarith only [this]
  refine ⟨_,⟨div_nonneg (sub_nonneg.mpr hy.1) hp.le,hu.trans hz.2⟩,hu,?_⟩
  have he := div_mul_cancel₀ (y-lo) hp.ne'
  unfold line
  linarith only [he]

theorem Bracket.bound (h : Bracket a b lo hi w) (ha : Setup a)
    (hc : w.Control x b k s t) (hx : 0 ≤ x) (hprev : Carry a b x lo k)
    (hp : Positive a.p.L b Y) (ht : theta a b Y ≤ time)
    (hen : 1 ≤ hi ∨ time < theta a b hi) (htt : t ≤ time) :
    x*K a.p a.p.L b Y ≤ k+s*(time-t) := by
  rcases le_total Y lo with hl|hl
  · exact (hprev _ hl hp).trans (le_add_of_nonneg_right
      (mul_nonneg hc.slope (sub_nonneg.mpr htt)))
  have hr := right_anchor hp ht (h.left.trans h.width.le) hen
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨u,hu,_,he⟩ := h.coord h1 ⟨hl,by simpa [line] using hr⟩
  subst Y
  exact hc.bound ha hp hx hu (h.at_line u hu) ((h.time u hu).trans ht)

/-- At the next left anchor, the previous lower time line must still
be below the end time. This is the overlap check of the integer sweep. -/
theorem Bracket.advance (h : Bracket a b lo hi w) (ha : Setup a)
    (hc : w.Control x b k s t) (hx : 0 ≤ x) (hprev : Carry a b x lo k)
    (htt : t ≤ time) (hz : z ∈ Icc (0:ℝ) 1)
    (hm : w.T.first ≤ w.T.last) (hov : w.T.eval z ≤ time)
    {k' : ℝ} (hk : k+s*(time-t) ≤ k') : Carry a b x (line z lo hi) k' := by
  intro y hy hp
  rcases le_total y lo with hl|hl
  · exact (hprev _ hl hp).trans ((le_add_of_nonneg_right
      (mul_nonneg hc.slope (sub_nonneg.mpr htt))).trans hk)
  obtain ⟨u,hu,huz,rfl⟩ := h.coord hz ⟨hl,hy⟩
  have he : w.T.eval u ≤ w.T.eval z := by
    unfold Ends.eval line
    linarith only [mul_nonneg (sub_nonneg.mpr huz) (sub_nonneg.mpr hm)]
  exact (hc.bound ha hp hx hu (h.at_line u hu) (he.trans hov)).trans hk

end Sharp.Windows.StripDP.Kernel
