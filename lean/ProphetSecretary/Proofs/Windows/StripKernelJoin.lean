module

public import ProphetSecretary.Proofs.Windows.StripKernelScale
public import ProphetSecretary.Proofs.Windows.StripMomentMatch
public import ProphetSecretary.Proofs.Windows.StripKernelChord
public import ProphetSecretary.Proofs.Windows.StripMesh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Connect the directed corrections and the two moment receipts to
a bracket. Enlarging either downward displacement lowers the corresponding
interpolant. Enlarging the upper displacement is safe because the two
moment estimates were compared in the polynomial check. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.Poly
open Set Single Kernel
open PackedMoment PackedMoment.Lanes
set_option maxHeartbeats 900000

structure Anchor (a : Test) (b Y : ℝ) (f : Moments ℝ) : Prop where
  positive : Positive a.p.L b Y
  time : f.t/Strip.Y ≤ theta a b Y
  mass_le : f.a/Strip.Y ≤ mass a.p.L b Y
  moment_le : moment a.p a.p.L b Y ≤ f.c/Strip.Y

variable {z : Strip} {u : ℝ} {a : Test} {f g : Moments ℝ}

structure ErrorsAt (a : Test) (z : Strip) (u : ℝ) (r v : ℝ) : Prop where
  rate : z.b u*a.p.L (a.t z.left) ≤ r
  inverse : 1/ζ a.p.L (z.b u) (a.t z.right) 0 ≤ v
  time : errorT (a.t z.left) (a.t z.right) r v ≤ z.et/Strip.Q
  mass_le : errorA (a.t z.left) (a.t z.right) r v ≤ z.ea/Strip.Q
  shift_le : Flow.shift a.p.L (a.t z.left) (a.t z.right) ≤ z.ec/Strip.Q

theorem Cleared.bracket {r v : ℝ} (hc : Cleared z f g u) (ha : Setup a)
    (hm : Mesh a) (hw : z.left < z.right) (hi : z.right ≤ a.m)
    (hmesh : Mesh.Bounds a z.left z.right (z.band f g).R (z.band f g).H z.lower)
    (hf : Anchor a (z.b u) (a.t z.left) f) (hg : Anchor a (z.b u) (a.t z.right) g)
    (he : ErrorsAt a z u r v) :
    Bracket a (z.b u) (a.t z.left) (a.t z.right) (z.band f g) ∧
    Lower a (a.t z.left) (a.t z.right) z.lower := by
  let T : Ends := ⟨f.t/Strip.Y,g.t/Strip.Y⟩
  let A : Ends := ⟨f.a/Strip.Y,g.a/Strip.Y⟩
  let C : Ends := ⟨f.c/Strip.Y,g.c/Strip.Y⟩
  have hm₀ : 0 < (a.m:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (hw.trans_le hi))
  have hl : 0 ≤ a.t z.left := div_nonneg (Nat.cast_nonneg _) hm₀.le
  have hlt : a.t z.left < a.t z.right :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hw) hm₀
  have hC : f.c ≤ g.c := hc.1
  have hmono : C.first ≤ C.last := div_le_div_of_nonneg_right hC (by unfold Strip.Y; positivity)
  have old := Kernel.Bracket.of_bounds ha hg.positive ha.hp.2.2.1 hl hlt he.rate he.inverse
    (Mesh.reciprocal ha hm hw hi hmesh) (Mesh.height ha hm hw hi hmesh)
    (T:=T) (A:=A) (C:=C) ⟨hf.time,hf.mass_le,hf.moment_le⟩
    ⟨hg.time,hg.mass_le,hg.moment_le⟩ hmono
  refine ⟨⟨hl,hlt,?_,?_⟩,Mesh.lower ha hm hw hi hmesh⟩
  · intro t ht
    have H := old.at_line t ht
    refine ⟨H.R,H.H,le_trans ?_ H.A,H.C.trans ?_⟩
    · exact line_le ht (sub_le_sub_left he.mass_le _) (sub_le_sub_left he.mass_le _)
    · have h : (C.last-C.first)*Flow.shift a.p.L (a.t z.left) (a.t z.right) ≤
          (g.c-f.c)/Strip.Y*(z.ec/Strip.Q) := by
        rw [sub_div]
        exact mul_le_mul_of_nonneg_left he.shift_le (sub_nonneg.mpr hmono)
      exact line_le ht (add_le_add_right h _) (add_le_add_right h _)
  · intro t ht
    exact (line_le ht (sub_le_sub_left he.time _) (sub_le_sub_left he.time _)).trans (old.time t ht)

theorem Anchor.of_receipt {s : Receipt} {p : Sharp.Windows.Strip.Input}
    {row : Sharp.Windows.Strip.Row} {i : ℕ} (ha : (p.full row).valid)
    (h0 : s.header = true) (hc : Sharp.Windows.Strip.Span (s.check p) 0 4000)
    (hi : i ≤ 4000) (hu : u ∈ Icc (0:ℝ) 1) (hl : Lanes.Valid z.l z.r)
    (hm : z.b u * s.P i ≤ 6400000000000) :
    Anchor (p.full row) (z.b u) ((p.full row).t i) (estimates z.l z.r (s.q i) u) := by
  have he : base z.l z.r u = z.b u := base_eq hl u
  rw [← he] at hm ⊢
  obtain ⟨hp,ht,ha',hc'⟩ := Lanes.anchor_bounds ha h0 hc hi hi hu hm
  exact ⟨hp,ht,ha',hc'⟩

end Sharp.Windows.StripDP.Poly
