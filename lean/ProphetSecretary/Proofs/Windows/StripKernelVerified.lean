module

public import ProphetSecretary.Proofs.Windows.StripKernelStop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single check covers every probability in a strip. The stopping
test uses the upper time and the control uses the first time in the block. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.Poly
open Set Single Kernel PackedMoment PackedMoment.Lanes
open Sharp.Windows.Strip
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : Input} {row : Row} {s : Receipt} {z : Poly.Strip} {u : ℝ} {a : Test}

def Strip.checkAll (z : Poly.Strip) (p : Input) (s : Receipt) : Bool :=
  decide (1 ≤ z.l ∧ z.l ≤ z.r ∧ z.r ≤ 1000 ∧ z.left < z.right ∧ z.right ≤ 4000 ∧
    z.left ≤ z.nxt ∧ z.nxt ≤ z.right ∧ z.r0 ≤ z.r1 ∧ z.h0 ≤ z.h1 ∧
    z.a < z.e ∧ z.e ≤ 4000) &&
  z.checkErrors p s && z.stopOK (s.q z.right) &&
  Poly.check z (encoded z.l z.r (s.q z.left)) (encoded z.l z.r (s.q z.right))

structure Applies (a : Test) (z : Poly.Strip) (u : ℝ) (w : Kernel.Band) : Prop where
  setup : Setup a
  cols : Lanes.Valid z.l z.r
  time : z.a < z.e
  last : z.e ≤ 4000
  lt : z.left < z.right
  low : z.left ≤ z.nxt
  high : z.nxt ≤ z.right
  bracket : Bracket a (z.b u) (a.t z.left) (a.t z.right) w
  lower : Lower a (a.t z.left) (a.t z.right) z.lower
  control : w.Control (z.x u) (z.b u) (z.off u) (z.speed u) z.start
  debit : DebitCheck w z.lower z.finish (z.x u) (z.debit u)
  overlap : w.T.eval z.fraction ≤ z.finish
  stop : 1 ≤ a.t z.right ∨ z.finish < theta a (z.b u) (a.t z.right)

def Strip.onMesh (z : Poly.Strip) (a : Test) :=
  Mesh.Bounds a z.left z.right ⟨z.r0/Strip.Q,z.r1/Strip.Q⟩ ⟨z.h0/Strip.Q,z.h1/Strip.Q⟩ z.lower

theorem Ready.applies (h : Ready p row s) (hc : z.checkAll p s = true)
    (hmesh : z.onMesh (p.full row)) (hu : u ∈ Icc (0:ℝ) 1) :
    ∃ w, Applies (p.full row) z u w := by
  simp only [Strip.checkAll,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hl,hlr,hr,hw,hi,hlo,hhi,hR,hH,ha,he⟩,herr⟩,hstop⟩,hpoly⟩ := hc
  have v : Lanes.Valid z.l z.r := ⟨hl,hlr,hr⟩
  have hs := Kernel.setup h.valid
  have hbase := (p.shape row).mesh (p.size row)
  have hm : Mesh (p.full row) := ⟨hbase.L,hbase.H⟩
  obtain ⟨⟨r,t,hE⟩,hL,hU⟩ := h.errors v hu hw hi herr
  have hd := Lanes.signs (z:=z) v hu hpoly
  have hf := Anchor.of_receipt (z:=z) h.valid h.header h.span (hw.le.trans hi) hu v hL
  have hg := Anchor.of_receipt (z:=z) h.valid h.header h.span hi hu v hU
  obtain ⟨hb,hlow⟩ := hd.bracket hs hm hw hi hmesh hf hg hE
  exact ⟨_,hs,v,ha,he,hw,hlo,hhi,hb,hlow,hd.control hu hR hH,hd.debit hl hlr hr,
    hd.overlap hw,Strip.stop v hu h hi hU hstop⟩

private theorem next_time (a : Test) (h : z.left < z.right) (hn : z.left ≤ z.nxt) :
    line z.fraction (a.t z.left) (a.t z.right) = a.t z.nxt := by
  have hh : z.fraction*((z.right:ℝ)-z.left) = (z.nxt:ℝ)-z.left := by
    rw [← Nat.cast_sub h.le,← Nat.cast_sub hn]
    exact div_mul_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr (Nat.sub_pos_of_lt h)))
  unfold line Test.t
  linear_combination hh / (a.m:ℝ)

variable {w : Kernel.Band}

theorem Applies.advance (h : Applies a z u w) (hu : u ∈ Icc (0:ℝ) 1)
    (hprev : Carry a (z.b u) (z.x u) (a.t z.left) (z.off u))
    {k : ℝ} (hk : z.off u + z.speed u*(z.finish-z.start) ≤ k) :
    Carry a (z.b u) (z.x u) (a.t z.nxt) k := by
  have hx : 0 ≤ z.x u := by
    have hu₀ := hu.1
    have hu₁ := sub_nonneg.mpr hu.2
    unfold Strip.x lin
    positivity
  have ht : z.start ≤ z.finish := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast h.time : (z.a:ℝ)+1 ≤ z.e) (by norm_num)
  rw [← next_time a h.lt h.low]
  exact h.bracket.advance h.setup h.control hx hprev ht (Strip.fraction_unit h.lt h.high)
    h.debit.1.le h.overlap hk

end Sharp.Windows.StripDP.Poly
