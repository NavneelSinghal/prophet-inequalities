module

public import ProphetSecretary.Proofs.IID.MiddleFields
public import ProphetSecretary.Proofs.IID.MiddleArcs
public import ProphetSecretary.Proofs.IID.MiddleImplement

/-! Read the three terminal coordinates of the delayed arc and evaluate
the surplus with signed fixed-point intervals. -/
@[expose] public section
open Real Set
namespace Sharp.IID.Middle

namespace Fields

variable {l : ℝ} {x : ℝ → Fin 4 → ℝ} {y : ℝ → Fin 7 → ℝ}

theorem implements (hl : l ∈ Icc 0.30 0.55) (hx : Solves first x) (hy : Solves second y)
    (hi : x 0 = ![l,0,1,0]) (hj : y 0 = ![l,x 1 1,x 1 2,x 1 3,0,1,0])
    (hr : ∀ t ∈ Icc (0:ℝ) 1, x t 1 < 1 ∧ 0 < x t 2)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, y t 1 < 1 ∧ 0 < y t 2 ∧ y t 6 ≤ 0.5)
    (hsep : τ < x 1 1) (hu : χ l (y 1 1) (y 1 2) < 1) :
    Implements l (surplus l (y 1 1) (y 1 2) (y 1 3)) := by
  obtain ⟨a,hT,hk,hZ⟩ := arcs hl hx hy hi hj hr hs hsep hu
  have he := a.toPath.implements
  rw [a.toPath_H,Arcs.H,hT,hk,hZ] at he
  exact he

end Fields

namespace Output

def one := Q.exact Q.scale
def target := Q.exact Fields.cInt
def exponent (L T : Q) := L.neg.mul (one.sub T)
def cut (L T K : Q) := (exponent L T).ex.add (((target.mul L).mul L.neg.ex).div K)
def residual (L T K Z : Q) :=
  (L.mul ((one.sub target).sub (L.neg.ex.mul Z))).add
    ((K.mul (exponent L T).ex).mul (cut L T K).ln)

def ok (L T K : Q) : Bool :=
  L.neg.expOK && (exponent L T).expOK && K.positive && (cut L T K).logOK &&
    decide ((cut L T K).hi < Q.scale)

theorem one_holds : one.Holds 1 := Q.val_scale ▸ Q.exact_holds Q.scale
theorem target_holds : target.Holds lower := Fields.cInt_val ▸ Q.exact_holds Fields.cInt

theorem holds {l t k z : ℝ} {L T K Z : Q} (hl : L.Holds l) (ht : T.Holds t)
    (hk : K.Holds k) (hz : Z.Holds z) (ho : ok L T K = true) :
    χ l t k < 1 ∧ (residual L T K Z).Holds (surplus l t k z) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain ⟨⟨⟨⟨he,hm⟩,hp⟩,hlog⟩,hlt⟩ := ho
  have hE := hl.neg.ex he
  have hM := (hl.neg.mul (one_holds.sub ht)).ex hm
  have hχ : (cut L T K).Holds (χ l t k) :=
    hM.add (((target_holds.mul hl).mul hE).div hk hp)
  exact ⟨hχ.2.trans_lt ((Q.val_lt.mpr hlt).trans_eq Q.val_scale),
    (hl.mul ((one_holds.sub target_holds).sub (hE.mul hz))).add
      ((hk.mul hM).mul (hχ.ln hlog))⟩

end Output
end Sharp.IID.Middle
