module

public import ProphetSecretary.Proofs.Prices.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
open Real Set
namespace Sharp.Prices.Cert

/-! Domain of the box search and its initial rate bounds.
For the two exponential estimates we use exact identities available
in the w coordinate. Since λ = −log(1−w), exp(−λ/2) = √(1−w) and
T₀(−log(1−W)) = W/(−log(1−W)). The latter bounds T₀(λ) from below
for w ≤ W. Thus the same two enclosing quantities needed by the
density test require one square root and one division, without
re-evaluating the Taylor polynomials at each of the box endpoints. -/

structure Box where
  w : ℕ
  W : ℕ
  d : ℕ
  D : ℕ
  g : ℕ
  G : ℕ
  h : ℕ
  H : ℕ
  t : ℕ
  F : ℕ

namespace Box
def initial : Box := ⟨0,Wmax,dn c₀ (S-Wmax),Vmax,0,Vmax,0,Vmax,0,S⟩
variable (b : Box)
structure Contains (u : Data) : Prop where
  cap : b.W ≤ Wmax
  theta : b.F ≤ S
  w : u.w ∈ Icc (val b.w) (val b.W)
  d : u.d ∈ Icc (val b.d) (val b.D)
  g : u.a-u.d ∈ Icc (val b.g) (val b.G)
  h : u.b-u.a ∈ Icc (val b.h) (val b.H)
  t : u.θ ∈ Icc (val b.t) (val b.F)

def q := S-b.W
def Q := S-b.w
def a := b.d+b.g
def A := b.D+b.G
def low := b.a+b.h
def B := min Vmax (b.A+b.H)
def gap := b.G+b.H
def mu := b.d+dn b.t (b.g+b.h)
def Mu := min Vmax (b.D+up b.F b.gap)
def smax := min Vmax (up (S-b.t) b.gap)
def ell := logLower b.w
def L := min Lmax (logUpper b.W)
def tau := max 73531418 (lo b.W (logUpper b.W))
def den := dn (root b.q) (S+p2 b.ell/32)

variable {b} {u : Data}
theorem initial_contains (h : u.ranges) : initial.Contains u := by
  obtain ⟨hw,hd,hg,hh,ht⟩ := h.initial_box
  have hn := dn_le c₀ (S-Wmax)
  rw [val_sub (by decide : Wmax ≤ S),val_one,val_c₀,val_Wmax] at hn
  exact ⟨le_rfl,le_rfl,by simpa [initial] using hw,
    ⟨hn.trans hd.1,hd.2.trans val_Vmax.ge⟩,by simpa [initial] using hg,
    by simpa [initial] using hh,by simpa [initial] using ht⟩

namespace Contains
theorem W_lt (c : b.Contains u) : val b.W < 1 :=
  (val_le.mpr c.cap).trans_lt (by rw [val_Wmax]; norm_num)
theorem q (c : b.Contains u) : val b.q ≤ u.q := by
  rw [Box.q,val_sub (c.cap.trans (by decide : Wmax ≤ S)),val_one]
  linarith [show 1-u.q ≤ val b.W from c.w.2]
theorem Q (c : b.Contains u) : u.q ≤ val b.Q := by
  rw [Box.Q,val_sub ((val_le.mp (c.w.1.trans c.w.2)).trans (c.cap.trans (by decide : Wmax ≤ S))),val_one]
  linarith [show val b.w ≤ 1-u.q from c.w.1]
theorem a (c : b.Contains u) : u.a ∈ Icc (val b.a) (val b.A) := by
  rw [Box.a,Box.A,val_add,val_add]
  constructor <;> linarith [c.d.1,c.d.2,c.g.1,c.g.2]
theorem b_bounds (c : b.Contains u) (h : u.ranges) :
    u.b ∈ Icc (val b.low) (val b.B) := by
  rw [Box.low,Box.B,val_min,val_Vmax,val_add,val_add]
  exact ⟨by linarith [c.h.1,c.a.1],le_min (h.bV.trans h.V_le) (by linarith [c.h.2,c.a.2])⟩
theorem gap (c : b.Contains u) : u.b-u.d ≤ val b.gap := by
  rw [Box.gap,val_add]
  linarith [c.g.2,c.h.2]
theorem db (c : b.Contains u) (h : u.ranges) :
    u.db ∈ Icc (val b.mu) (val b.Mu) := by
  rw [Box.mu,Box.Mu,val_min,val_Vmax,val_add,val_add]
  refine ⟨?_,le_min (by linarith [h.dbV,h.V_le]) ?_⟩
  · have hg : val (b.g+b.h) ≤ u.b-u.d := by rw [val_add]; linarith [c.g.1,c.h.1]
    exact add_le_add c.d.1 ((dn_le _ _).trans (mul_le_mul c.t.1 hg (nn _) h.θ.1.le))
  · exact add_le_add c.d.2 ((mul_le_mul c.t.2 c.gap (sub_nonneg.mpr (h.da.trans h.ab).le)
      (nn _)).trans (le_up _ _))
theorem smax (c : b.Contains u) (h : u.ranges) : u.b-u.db ≤ val b.smax := by
  rw [Box.smax,val_min,val_Vmax]
  refine le_min (by linarith [h.d_pos,h.db_bounds.1,h.bV,h.V_le]) ?_
  have hθ : 1-u.θ ≤ val (S-b.t) :=
    (sub_le_sub_left c.t.1 1).trans (by rw [← val_one]; exact val_sub_le _ _)
  have he : u.b-u.db = (1-u.θ)*(u.b-u.d) := by unfold Data.db; ring
  rw [he]
  exact (mul_le_mul hθ c.gap (sub_nonneg.mpr (h.da.trans h.ab).le) (nn _)).trans (le_up _ _)

theorem log_eq (u : Data) : -log (1-u.w) = u.l := by simp [Data.w,Data.q]
theorem rates (c : b.Contains u) (h : u.ranges) : u.l ∈ Icc (val b.ell) (val b.L) := by
  rw [Box.L,val_min,val_Lmax]
  exact ⟨(log_lower c.w.1 (by linarith [h.w_lt])).trans (log_eq u).le,
    le_min h.1.2 ((log_eq u).ge.trans (log_upper c.w.2 c.W_lt))⟩

theorem tau_endpoint : val 73531418 ≤ T₀ 0.65 := by
  have he := (abs_le.mp (Real.exp_bound (x := -0.65) (by norm_num) (n := 12) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  rw [T₀_eq (by norm_num),le_div_iff₀ (by norm_num)]
  norm_num [val,S]
  linarith

theorem tau (c : b.Contains u) (h : u.ranges) : val b.tau ∈ Ioc 0 (T₀ u.l) := by
  have hw := sub_pos.mpr c.W_lt
  have hl : u.l ≤ -log (1-val b.W) :=
    (log_eq u).ge.trans (neg_le_neg (Real.log_le_log hw (sub_le_sub_left c.w.2 1)))
  have hp := h.l_pos.trans_le hl
  rw [Box.tau,val_max]
  refine ⟨lt_max_of_lt_left (val_pos.mpr (by decide)),max_le
    (tau_endpoint.trans (T₀_antitone h.1.2)) ((lo_le _ _).trans (le_trans ?_ (T₀_antitone hl)))⟩
  rw [T₀_eq hp,neg_neg,Real.exp_log hw,sub_sub_cancel]
  exact div_le_div_of_nonneg_left (nn _) hp (log_enclosure c.W_lt).2

theorem half_exp (u : Data) : sqrt u.q = exp (-u.l/2) := by
  have he : u.q = exp (-u.l/2)^2 := by rw [sq,← exp_add]; unfold Data.q; congr 1; ring
  rw [he, Real.sqrt_sq (exp_pos _).le]

theorem den (c : b.Contains u) (h : u.ranges) :
    val b.den ≤ exp (-u.l/2)*(1+u.l^2/32) := by
  refine (dn_le _ _).trans (mul_le_mul ?_ ?_ (nn _) (exp_pos _).le)
  · exact (root_le _).trans ((Real.sqrt_le_sqrt c.q).trans (half_exp u).le)
  rw [val_add,val_one]
  have hf := floor_le (p2 b.ell) 32
  norm_num at hf
  exact add_le_add le_rfl (hf.trans (div_le_div_of_nonneg_right
    ((p2_le _).trans (pow_le_pow_left₀ (nn _) (c.rates h).1 2)) (by norm_num)))

end Contains
end Box
end Sharp.Prices.Cert
