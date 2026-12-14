module

public import ProphetSecretary.Proofs.Witness.Online
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Sharp.PS.Witness

/-- Power-basis polynomial, with the local draw index as variable. -/
structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ

namespace Cubic
def add (x y : Cubic) : Cubic := ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.e+y.e⟩
def sub (x y : Cubic) : Cubic := ⟨x.a-y.a, x.b-y.b, x.c-y.c, x.e-y.e⟩
def scale (s : ℤ) (x : Cubic) : Cubic := ⟨s*x.a, s*x.b, s*x.c, s*x.e⟩
def shift (x : Cubic) : Cubic :=
  ⟨x.a+x.b+x.c+x.e, x.b+2*x.c+3*x.e, x.c+3*x.e, x.e⟩

def val (x : Cubic) (t : ℕ) := x.a + t * (x.b + t * (x.c + t * x.e))

/-- The four Bernstein coefficients on [0,t] after clearing denominators. -/
def valid (x : Cubic) (t : ℕ) : Bool :=
  decide (0 ≤ x.a) && decide (0 ≤ 3*x.a + x.b*t) &&
  decide (0 ≤ 3*x.a + 2*x.b*t + x.c*t*t) && decide (0 ≤ x.val t)

noncomputable def ev (x : Cubic) (t : ℝ) :=
  x.a + t * (x.b + t * (x.c + t * x.e))

theorem val_eq (x : Cubic) (t : ℕ) : (x.val t:ℝ) = x.ev t := by
  simp [val,ev]

theorem add_ev (x y : Cubic) (t : ℝ) : (x.add y).ev t = x.ev t + y.ev t := by
  simp [ev,add]; ring

theorem sub_ev (x y : Cubic) (t : ℝ) : (x.sub y).ev t = x.ev t - y.ev t := by
  simp [ev,sub]; ring

theorem scale_ev (s : ℤ) (x : Cubic) (t : ℝ) : (x.scale s).ev t = s*x.ev t := by
  simp [ev,scale]; ring

theorem shift_ev (x : Cubic) (t : ℝ) : x.shift.ev t = x.ev (t+1) := by
  simp [ev,shift]; ring

/-- The Bernstein expansion proves the sign simultaneously at all draw
indices. When t = 0 only the first coefficient is needed. -/
theorem valid_ev {x : Cubic} {t : ℕ} (h : x.valid t) {i : ℕ} (hi : i ≤ t) :
    0 ≤ x.ev i := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := h
  have ha' : 0 ≤ (x.a:ℝ) := by exact_mod_cast ha
  have hb' : 0 ≤ 3*(x.a:ℝ) + x.b*t := by exact_mod_cast hb
  have hc' : 0 ≤ 3*(x.a:ℝ) + 2*x.b*t + x.c*t*t := by exact_mod_cast hc
  have hd' : 0 ≤ x.ev t := by rw [← val_eq]; exact_mod_cast hd
  rcases Nat.eq_zero_or_pos t with ht | ht
  · have : i = 0 := by omega
    simpa [ev,this] using ha'
  have hu : 0 ≤ (t:ℝ)-i := sub_nonneg.mpr (Nat.cast_le.mpr hi)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (t:ℝ)^3 by positivity)
  rw [mul_zero, show (t:ℝ)^3 * x.ev i =
    x.a * ((t:ℝ)-i)^3 +
    (3*(x.a:ℝ)+x.b*t)*i*((t:ℝ)-i)^2 +
    (3*(x.a:ℝ)+2*x.b*t+x.c*t*t)*(i:ℝ)^2*((t:ℝ)-i) +
    x.ev t * (i:ℝ)^3 by unfold ev; ring]
  positivity

theorem compare {x y : Cubic} {t : ℕ} (h : (x.sub y).valid t) {i : ℕ} (hi : i ≤ t) :
    y.ev i ≤ x.ev i := by
  simpa only [sub_ev, sub_nonneg] using valid_ev h hi

end Cubic

/-- The interval [k,k+width] is handled with constant cutoff indices r
for the rejected state and q for the pending state. -/
structure Block where
  k : ℕ
  width : ℕ
  r : ℕ
  q : ℕ
  V : Cubic
  W : Cubic

def unitV : Cubic := ⟨S,0,0,0⟩
def unitW (k : ℕ) : Cubic := ⟨((k:ℤ)+1)*S,S,0,0⟩

theorem unitV_ev (t : ℝ) : unitV.ev t = S := by simp [unitV, Cubic.ev]
theorem unitW_ev (k : ℕ) (t : ℝ) : (unitW k).ev t = ((k:ℝ)+t+1)*S := by
  simp [unitW, Cubic.ev]; ring

namespace Block

/-- The four cutoff comparisons and the three Bellman inequalities
(including both alternatives in the maximum). The last two terms of the
pending residual allow a unit each for rounding the draw and the average. -/
def valid (b : Block) : Bool :=
  let t := b.width - 1
  let c := unitW b.k
  let v := b.V.shift
  let w := ((b.W.shift.scale denom).sub
      ((b.W.scale (slope b.q)).add (c.scale (intercept b.q + denom)))).sub
        ((unitW (b.k+1)).scale denom)
  decide (b.r ≤ m) && decide (b.q ≤ m) &&
  (b.V.sub (unitV.scale (low b.r))).valid t &&
  ((unitV.scale (y b.r)).sub b.V).valid t &&
  (b.W.sub (c.scale (low b.q))).valid t &&
  ((c.scale (y b.q)).sub b.W).valid t &&
  ((v.scale denom).sub
      ((b.V.scale (slope b.r)).add (unitV.scale (intercept b.r + denom)))).valid t &&
  (w.sub ((unitV.scale d).scale denom)).valid t &&
  (w.sub (v.scale denom)).valid t

theorem correct {b : Block} (h : b.valid)
    (h0 : Holds b.k b.V.a b.W.a) :
    Holds (b.k+b.width) (b.V.val b.width) (b.W.val b.width) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hr,hq⟩,hl⟩,hu⟩,hl'⟩,hu'⟩,hv⟩,hw⟩,hw'⟩ := h
  suffices hh : ∀ i ≤ b.width, Holds (b.k+i) (b.V.ev i) (b.W.ev i) by
    rw [Cubic.val_eq, Cubic.val_eq]
    exact hh _ le_rfl
  intro i hi
  induction i with
  | zero => simpa [Cubic.ev] using h0
  | succ i ih =>
    have ht : i ≤ b.width - 1 := by omega
    have vl := Cubic.compare hl ht
    have vu := Cubic.compare hu ht
    have wl := Cubic.compare hl' ht
    have wu := Cubic.compare hu' ht
    have dv := Cubic.compare hv ht
    have dw := Cubic.compare hw ht
    have dw' := Cubic.compare hw' ht
    simp only [Cubic.scale_ev, Cubic.add_ev, Cubic.sub_ev, Cubic.shift_ev, unitV_ev, unitW_ev,
      Int.cast_natCast, Int.cast_add, Nat.cast_add, Nat.cast_one] at vl vu wl wu dv dw dw'
    rw [Nat.cast_succ, Nat.add_succ]
    apply advance (ih (by omega)) hr hq
    · exact vl
    · exact vu
    · simpa only [Nat.cast_add] using wl
    · simpa only [Nat.cast_add] using wu
    · exact dv
    · push_cast
      linarith only [dw]
    · push_cast
      linarith only [dw']
end Block

end Sharp.PS.Witness
