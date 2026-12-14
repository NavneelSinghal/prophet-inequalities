module

public import ProphetSecretary.Proofs.Windows.StripNatSpatial
import Mathlib.Tactic.Ring

/-! Sampling preserves the affine extension above a probability cap
and agreement between the tail and top of adjacent bands. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.NatControl
open Set Integer

variable {x y z w : ℝ} {p q r : Column}

theorem sample_extension {A C B F : ℝ}
    (hxz : x < z) (hz : z ≤ 1) (hy : y = (x+z)/2) (hw : w ∈ Icc x z)
    (hp : p.tail = A-(x-C)*B*F) (hq : q.tail = A-(y-C)*B*F)
    (hr : r.tail = A-(z-C)*B*F) (fp : p.g = F) (fq : q.g = F) (fr : r.g = F) :
    (sample x y z w p q r).tail = A-(w-C)*B*F ∧ (sample x y z w p q r).g = F := by
  have hs := spatial hxz hz hw y p q r
  generalize (w-x)/(z-x) = u at hs
  constructor
  · rw [hs.tail,hp,hq,hr,hy,hs.pos]
    unfold quad line
    ring
  -- At the right endpoint, 1-w may be zero. Sampling there returns r.
  by_cases he : w = z
  · subst w
    simpa [sample,hxz.ne'] using fr
  have hne := sub_ne_zero.mpr ((lt_of_le_of_ne hw.2 he).trans_le hz).ne'
  apply mul_left_cancel₀ hne
  rw [hs.g,fp,fq,fr,hy,hs.pos]
  unfold quad line
  ring

theorem sample_agree {p' q' r' : Column}
    (hp : p.tail = p'.top) (hq : q.tail = q'.top) (hr : r.tail = r'.top)
    (fp : p.g = p'.f) (fq : q.g = q'.f) (fr : r.g = r'.f) :
    (sample x y z w p q r).tail = (sample x y z w p' q' r').top ∧
    (sample x y z w p q r).g = (sample x y z w p' q' r').f := by
  unfold sample
  split
  · exact ⟨hp,fp⟩
  split
  · exact ⟨hr,fr⟩
  simp only [interior,hp,hq,hr,fp,fq,fr,and_self]

end Sharp.Windows.StripDP.NatControl
