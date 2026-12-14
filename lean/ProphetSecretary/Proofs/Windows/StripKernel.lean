module

public import ProphetSecretary.Proofs.Windows.StripKernelCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two inputs to the strip charge and debit bounds. Both use the
canonical tables at the upper time and lower probability of each grid
cell. The probability controls are evaluated at a single strip parameter
u, so any proof of the polynomial sign conditions can be used. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Sharp.Windows.StripDP.Kernel
open Single

variable {a : Test} {i j : ℕ} {D : Bool} {w : Band}
variable {Y b t time x s k lo hi u v : ℝ}

/-- The non-kernel fields of validity can be checked before either table
has been chosen. -/
theorem valid (hm : 0 < a.m) (hn : 0 < a.n) (hg : a.g ∈ Ioo (0:ℝ) 1)
    (hp : a.p.valid a.g) (hs : a.star ∈ Icc 0 a.q₀)
    (hq : a.q₀ ∈ Icc 0 a.q₁) (hq' : a.q₁ ≤ 1) (hstar : ∃ i ≤ a.m, a.star = a.t i)
    (hmin : a.pmin ∈ Icc 0 (a.β*a.q₀))
    (hl : ∀ x ∈ unit, a.g ≤ a.p.L x ∧ a.p.L x ≤ a.p.U x)
    (hw : ∀ i < a.m, a.hlow i ∈ Icc 0 (h (a.t i)) ∧
      ∃ w, ∀ x ∈ Ioo (a.t i) (a.t (i+1)), a.p.ω x = w) :
    (tables a).valid := by
  have ha : Setup a := ⟨hg,hp,fun _ hx => hg.1.trans_le (hl _ hx).1⟩
  refine ⟨hm,hn,hg,hp,hs,hq,hq',hstar,hmin,hl,fun i hi =>
    ⟨(hw i hi).1,(hw i hi).2,?_⟩⟩
  exact fun _ _ _ ht _ hb _ hy => ha.bounds hi ht hb hy

/-- Conversion from the nonnegative speed polynomials used in the K test
to the stored lines between the first and last time cells. -/
theorem surface_upper {k₀ k₁ k₂ s₀ s₁ s₂ : ℝ} {p q r : Ends}
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (h₀ : k₀ ≤ p.first) (h₁ : k₁ ≤ q.first) (h₂ : k₂ ≤ r.first)
    (g₀ : k₀+s₀*(time-t) ≤ p.last) (g₁ : k₁+s₁*(time-t) ≤ q.last)
    (g₂ : k₂+s₂*(time-t) ≤ r.last) :
    quad u k₀ k₁ k₂ + quad u s₀ s₁ s₂*(line v t time-t) ≤ surface u v p q r := by
  have hh := quad_nonneg hu (sub_nonneg.mpr (line_le hv h₀ g₀))
    (sub_nonneg.mpr (line_le hv h₁ g₁)) (sub_nonneg.mpr (line_le hv h₂ g₂))
  simp only [surface,Ends.eval,quad,line] at hh ⊢
  linarith only [hh]

theorem term_strip (ha : Setup a) (hi' : i < a.m)
    (hbr : Bracket a (a.u (j-1)) lo hi w)
    (hc : w.Control (a.u j) (a.u (j-1)) k s t)
    (hprev : Carry a (a.u (j-1)) (a.u j) lo k)
    (hen : 1 ≤ hi ∨ a.t (i+1) < theta a (a.u (j-1)) hi)
    (ht : t ≤ a.t (i+1)) {p q r : Ends}
    (hline : k+s*(a.t (i+1)-t) ≤ surface u v p q r) :
    term (tables a) D i j ≤ surface u v p q r := by
  have aux (y : ℝ) (hy : y ∈ endpoints a i j) :
      a.u j*K a.p a.p.L (a.u (j-1)) y ≤ surface u v p q r := by
    have hp := ha.positive (t_unit hi').2 (u_nonneg _ _) hy
    exact (hbr.bound ha hc (u_nonneg _ _) hprev hp hy.2.2 hen ht).trans hline
  apply ha.term_le hi' _ aux
  simpa [K,Weights.H] using aux 0 (ha.zero hi' j)

/-- Lower chord for L on the current bracket, and a lower bound before
it. In the checker the two endpoints have already been shifted down
by the same interpolation error. -/
structure Lower (a : Test) (lo hi : ℝ) (L : Ends) : Prop where
  decreasing : L.last ≤ L.first
  before : ∀ Y ∈ Icc 0 lo, L.first ≤ a.p.L Y
  chord : ∀ z ∈ Icc (0:ℝ) 1, L.eval z ≤ a.p.L (line z lo hi)

variable {L : Ends} {d : ℝ}

/-- The cleared lower comparison for x(1−x)·L. No division by the
probability is used at either endpoint. -/
def DebitCheck (w : Band) (L : Ends) (time x d : ℝ) :=
  w.T.first < w.T.last ∧ w.T.first ≤ time ∧
  d*(w.T.last-w.T.first) ≤ x*(1-x)*
    (L.first*(w.T.last-w.T.first)-(L.first-L.last)*(time-w.T.first))

theorem DebitCheck.lower (h : DebitCheck w L time x d)
    (hs : Bracket a b lo hi w) (hl : Lower a lo hi L)
    (hx : x ∈ unit) (hp : Positive a.p.L b Y)
    (ht : theta a b Y ≤ time) (hen : 1 ≤ hi ∨ time < theta a b hi) :
    d ≤ x*(1-x)*a.p.L Y := by
  obtain ⟨hpos,hfirst,hcheck⟩ := h
  have hdt := sub_pos.mpr hpos
  have hmain : L.first*(w.T.last-w.T.first)-(L.first-L.last)*(time-w.T.first)
      ≤ a.p.L Y*(w.T.last-w.T.first) := by
    rcases le_total Y lo with hy|hy
    · exact (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hl.decreasing)
        (sub_nonneg.mpr hfirst))).trans
        (mul_le_mul_of_nonneg_right (hl.before Y ⟨hp.hy.1,hy⟩) hdt.le)
    have he := right_anchor hp ht (hs.left.trans hs.width.le) hen
    have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
    obtain ⟨z,hz,_,heq⟩ := hs.coord h1 ⟨hy,by simpa [line] using he⟩
    subst Y
    have H := mul_le_mul_of_nonneg_left ((hs.time z hz).trans ht)
      (sub_nonneg.mpr hl.decreasing)
    have H' := mul_le_mul_of_nonneg_right (hl.chord z hz) hdt.le
    unfold Ends.eval at H H'
    unfold line at H H' ⊢
    linarith only [H,H']
  apply le_of_mul_le_mul_right _ hdt
  rw [mul_assoc (x*(1-x))]
  exact hcheck.trans (mul_le_mul_of_nonneg_left hmain (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)))

theorem debit_strip (ha : Setup a) (hi' : i < a.m) (hj : 0 < j) (hj' : j ≤ a.n)
    (hbr : Bracket a (a.u (j-1)) lo hi w) (hl : Lower a lo hi L)
    (hen : 1 ≤ hi ∨ a.t (i+1) < theta a (a.u (j-1)) hi)
    (hc : DebitCheck w L (a.t (i+1)) (a.u j) d)
    (hs : 0 ≤ s) {c : Fee} (hfee : c.credit ≤ s*d) :
    c.credit ≤ s*(1-(tables a).u j)*(tables a).debit i j := by
  have hn : 0 < (a.n:ℝ) := by exact_mod_cast hj.trans_le hj'
  have hu : a.u j ∈ unit := ⟨u_nonneg _ _,(div_le_one hn).mpr (by exact_mod_cast hj')⟩
  refine ha.debit_le hi' hj hs hj' ?_
  intro y hy
  have hp := ha.positive (t_unit hi').2 (u_nonneg _ _) hy
  exact hfee.trans ((mul_le_mul_of_nonneg_left (hc.lower hbr hl hu hp hy.2.2 hen) hs).trans_eq
    (by ring))

end Sharp.Windows.StripDP.Kernel
