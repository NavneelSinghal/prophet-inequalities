module

public import ProphetSecretary.Proofs.Windows.StripKernelScale
public import ProphetSecretary.Proofs.Windows.StripPackedKnot
public import ProphetSecretary.Proofs.Windows.StripPrefixGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Each mesh word holds 4001 dyadic ordinates with 72 bits per node.
The shifted endpoints already contain the corrections, so the three
packed comparisons have correction zero. -/
@[expose] public section
namespace Sharp.Windows.StripDP.Poly
open Sharp.PackedOrder Kernel.Mesh

structure MeshWords where
  R : ℕ
  H : ℕ
  L : ℕ

namespace MeshWords

def node (w : MeshWords) (p : Sharp.Windows.Strip.Input) (D : ℕ → ℤ) (i : ℕ) :=
  let r := digit w.R 72 i
  let h := digit w.H 72 i
  let l := digit w.L 72 i
  let x := p.d.L i
  decide (r ≤ 2^52 ∧ h ≤ 2^52 ∧ l ≤ 2^52 ∧ 0 < x ∧
    2^50 * 10^9 ≤ r*x ∧ 2^50 * D i ≤ h*(4000*10^9:ℤ) ∧
    l*(10^9:ℤ) ≤ 2^50*x)

def lane (up : Bool) (data i j x y : ℕ) :=
  decide (x ≤ 2^52 ∧ y ≤ 2^52 ∧
    if up then digit data 72 i ≤ x ∧ digit data 72 j ≤ y
    else x ≤ digit data 72 i ∧ y ≤ digit data 72 j) &&
  knot up data (i+1) (j-i-1) x y 0

def check (w : MeshWords) (z : Strip) :=
  decide (z.left < z.right ∧ z.right ≤ 4000 ∧ z.right-z.left ≤ 256 ∧ z.dl ≤ z.ll) &&
  lane true w.R z.left z.right z.r0 z.r1 &&
  lane true w.H z.left z.right z.h0 z.h1 &&
  lane false w.L z.left z.right z.ll (z.ll-z.dl)

noncomputable section

def Good (data : ℕ) (up : Bool) (f : ℕ → ℝ) :=
  ∀ i ≤ 4000, digit data 72 i ≤ 2^52 ∧ directed up (Strip.Q*f i) (digit data 72 i)

structure Valid (w : MeshWords) (a : Test) : Prop where
  r : Good w.R true (fun i => 1/a.p.L (a.t i))
  h : Good w.H true (fun i => a.p.H (a.t i))
  l : Good w.L false (fun i => a.p.L (a.t i))

variable {w : MeshWords} {a : Test} {z : Strip}

theorem valid {p : Sharp.Windows.Strip.Input} (row : Sharp.Windows.Strip.Row)
    {D : ℕ → ℤ} (hs : ∀ i ≤ 4000, D i = Sharp.Windows.Strip.GridCost.subtotal p.weight i)
    (hc : ∀ i ≤ 4000, w.node p D i = true) : w.Valid (p.full row) := by
  simp only [node,decide_eq_true_eq] at hc
  have he (i) : (p.full row).p.L ((p.full row).t i) = (p.d.L i:ℝ)/10^9 := by
    have hu : (p.full row).p.L ((p.full row).t i) =
        Sharp.Windows.Strip.scaled p.d.L i := p.left row i
    norm_num [hu,Sharp.Windows.Strip.scaled,StripChord.S]
  constructor <;> intro i hi
  · obtain ⟨hr,_,_,hp,hx,_⟩ := hc i hi
    have hx' := (Int.cast_le (R:=ℝ)).mpr hx
    have hp' : (0:ℝ) < p.d.L i := by exact_mod_cast hp
    refine ⟨hr,?_⟩
    change Strip.Q*(1/_) ≤ _
    rw [he,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    norm_num [Strip.Q] at hx' ⊢
    linarith only [hx']
  · obtain ⟨_,hh,_,_,_,hx,_⟩ := hc i hi
    have hx' := (Int.cast_le (R:=ℝ)).mpr hx
    refine ⟨hh,?_⟩
    change Strip.Q*(p.full row).p.H ((p.full row).t i) ≤ _
    rw [p.H_node row hi,← hs i hi]
    norm_num [Strip.Q,StripChord.S] at hx' ⊢
    linarith only [hx']
  · obtain ⟨_,_,hl,_,_,_,hx⟩ := hc i hi
    have hx' := (Int.cast_le (R:=ℝ)).mpr hx
    refine ⟨hl,?_⟩
    change _ ≤ Strip.Q*(p.full row).p.L ((p.full row).t i)
    rw [he]
    norm_num [Strip.Q] at hx' ⊢
    linarith only [hx']

/-- The shifted charges and blocked weights of the other rows in this
profile do not change any of these three mesh columns. -/
theorem reuse {p q : Sharp.Windows.Strip.Input} {r : Sharp.Windows.Strip.Row}
    (row : Sharp.Windows.Strip.Row)
    (he : q = {p with omega := q.omega, charge := q.charge})
    (h : w.Valid (p.full r)) : w.Valid (q.full row) := by
  rw [he]
  exact ⟨h.r,h.h,h.l⟩

private theorem lane_sound {data i j x y : ℕ} {up : Bool} {f : ℕ → ℝ}
    (hi : i < j) (hj : j ≤ 4000) (hn : j-i ≤ 256)
    (good : Good data up f) (hc : lane up data i j x y = true) :
    ∀ k, i ≤ k → k ≤ j →
      directed up (f k) ((⟨x/Strip.Q,y/Strip.Q⟩ : Ends).eval (coord i j k)) := by
  simp only [lane,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hx,hy,ends⟩,test⟩ := hc
  let m := j-i-1
  have hm : m < 256 := by unfold m; omega
  have he : i+(m+1) = j := by unfold m; omega
  have hq : 0 < Strip.Q := by unfold Strip.Q; positivity
  have edge (k v : ℕ) (hk : k ≤ 4000)
      (hs : if up then digit data 72 k ≤ v else v ≤ digit data 72 k) :
      directed up (f k) (v/Strip.Q) := by
    have hu := (good k hk).2
    cases up <;> simp only [directed,Bool.false_eq_true,ite_true,ite_false] at hs hu ⊢
    · exact (div_le_iff₀' hq).mpr ((Nat.cast_le.mpr hs).trans hu)
    · exact (le_div_iff₀' hq).mpr (hu.trans (Nat.cast_le.mpr hs))
  have fits : (⟨data,x,y,0⟩ : Kernel.Mesh.Column).Fits up i m f ⟨x/Strip.Q,y/Strip.Q⟩ Strip.Q 0 := by
    refine ⟨hq,hx,hy,Nat.zero_le _,fun t ht => (good _ (by omega : i+1+t ≤ 4000)).1,
      fun t ht => (good _ (by omega : i+1+t ≤ 4000)).2,?_,?_,by simp,?_,?_⟩
    · apply edge _ _ (by omega)
      cases up <;> exact ends.1
    · rw [he]
      apply edge _ _ hj
      cases up <;> exact ends.2
    all_goals simp [absorbs,mul_div_cancel₀ _ hq.ne']
  have hh := Kernel.Mesh.Column.sound hm fits test
  rwa [he] at hh

theorem bounds (hw : w.Valid a) (hc : w.check z = true) (f g : Moments ℝ) :
    Kernel.Mesh.Bounds a z.left z.right (z.band f g).R (z.band f g).H z.lower := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hi,hj,hn,hd⟩,hr⟩,hh⟩,hl⟩ := hc
  have he : z.lower = ⟨z.ll/Strip.Q, (↑(z.ll-z.dl:ℕ):ℝ)/Strip.Q⟩ := by
    rw [Nat.cast_sub hd]; rfl
  rw [he]
  refine ⟨?_,lane_sound hi hj hn hw.r hr,lane_sound hi hj hn hw.h hh,lane_sound hi hj hn hw.l hl⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by unfold Strip.Q; positivity)

end
end MeshWords
end Sharp.Windows.StripDP.Poly
