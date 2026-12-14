module

public import ProphetSecretary.Proofs.Windows.StripExactData
import Mathlib.Tactic.Linarith

/-! The two branches of the potential at a rational point. A point
witness supplies a log interval only for the second branch. The
exponential intervals also give the two bounds for the transformed
ordinate used in the live-edge test. -/
@[expose] public section
open Real Set
namespace Sharp.Windows.Strip.Exact

structure Trans where
  checkLog : ℚ → ℚ → ℚ → Bool
  checkExp : ℚ → ℚ → ℚ → Bool
  log_mem : ∀ {x l h}, checkLog x l h = true → log (x:ℝ) ∈ Icc (l:ℝ) (h:ℝ)
  exp_mem : ∀ {x l h}, checkExp x l h = true → exp (x:ℝ) ∈ Icc (l:ℝ) (h:ℝ)

structure Point where
  r : ℚ
  logL : ℚ
  logH : ℚ
  eL : ℚ
  eH : ℚ

namespace Point
variable (p : Point) (n : Node)

def value (w : ℚ) : ℚ :=
  if p.r ≤ n.k then n.H+(1-n.y/n.k)*(p.r-n.k)+n.A*(p.r-n.k)^2/2
  else n.H+p.r-n.k-n.y*w
def v := p.value n p.logH
def w := p.value n p.logL
def ql := p.r / p.eH
def qh := p.r / p.eL

def ok (T : Trans) : Bool :=
  decide (n.y ≤ p.r ∧ 0 < p.eL) &&
  (decide (p.r ≤ n.k) || T.checkLog (p.r/n.k) p.logL p.logH) &&
  T.checkExp (n.b*p.v n) p.eL 4 &&
  T.checkExp (n.b*p.w n) 0 p.eH

structure Valid : Prop where
  lower : (p.v n : ℝ) ≤ n.P p.r
  upper : n.P p.r ≤ (p.w n : ℝ)
  positive : 0 < (p.eL : ℝ)
  exp : (p.eL : ℝ) ≤ Real.exp (n.b*n.P p.r)
  left : (p.ql : ℝ) ≤ n.Q p.r
  right : n.Q p.r ≤ (p.qh : ℝ)

variable {n p} {T : Trans}

theorem sound (hs : n.Shape) (hp : p.ok n T = true) : p.Valid n := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at hp
  obtain ⟨⟨⟨⟨hr,he⟩,hl⟩,ha⟩,hb⟩ := hp
  have hr' : (n.y:ℝ) ≤ p.r := Rat.cast_le.mpr hr
  have hpos := hs.y_pos.trans_le hr'
  have hv : (p.v n : ℝ) ≤ n.P p.r ∧ n.P p.r ≤ (p.w n : ℝ) := by
    by_cases h : p.r ≤ n.k
    · have h' : (p.r:ℝ) ≤ n.k := Rat.cast_le.mpr h
      simp only [v,w,value,ite_eq_left h,Node.P,Potential.P_quad hr' h',Potential.quad,Potential.p]
      push_cast
      exact ⟨le_rfl,le_rfl⟩
    · have h' : (n.k:ℝ) ≤ p.r := Rat.cast_le.mpr (le_of_not_ge h)
      have hh := T.log_mem (hl.resolve_left h)
      rw [Rat.cast_div] at hh
      simp only [v,w,value,ite_eq_right h,Node.P,Potential.P_tail hs.yk.le (hs.y_pos.trans hs.yk) h',
        Potential.tail]
      push_cast
      exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left hh.2 hs.y_pos.le) _,
        sub_le_sub_left (mul_le_mul_of_nonneg_left hh.1 hs.y_pos.le) _⟩
  have he' : (0:ℝ) < p.eL := by exact_mod_cast he
  have lo := (T.exp_mem ha).1
  have hi := (T.exp_mem hb).2
  rw [Rat.cast_mul] at lo hi
  have h₁ := lo.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.1 hs.b_pos.le))
  have h₂ := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 hs.b_pos.le)).trans hi
  refine ⟨hv.1,hv.2,he',h₁,?_,?_⟩
  · rw [ql,Rat.cast_div,Node.Q,Potential.Q,exp_neg,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hpos.le (exp_pos _) h₂
  · rw [qh,Rat.cast_div,Node.Q,Potential.Q,exp_neg,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hpos.le he' h₁

end Point
end Sharp.Windows.Strip.Exact
