module

public import ProphetSecretary.Proofs.Fixed.CertArithmetic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert
open IID.Middle DirectCheck

/-! Coefficients shared by all bins in one box. The checks on the two
duration brackets and the affine moments do not depend on the tangent. -/

variable {d : Box} {b : Bin} {l a z G k : ℝ} {t : Tangent}

/-- The two pairs of earlier eligibility durations can be rounded
down, including when the mark is above the certified root bound. -/
def Node.basic (d : Box) (n : Node) : Bool :=
  decide (n.x ≤ n.y ∧ 0 ≤ n.mark d ∧ 0 ≤ n.r ∧ n.r ≤ Q.scale ∧
    n.r ≤ n.h ∧ n.h ≤ Q.scale ∧ n.r ≤ n.r0 + (n.x-n.mark d) ∧
    n.h ≤ max n.r (n.h0 + (n.x-n.mark d)))

structure Coeff where
  n : Node
  prof : Q
  neg : Q
  late : Q
  C : Q

structure Coeff.Valid (d : Box) (hd : d.ok = true) (c : Coeff) : Prop where
  basic : c.n.basic d = true
  low : CheckMoment.Below (Q.val d.l.lo) (Q.val d.a.lo) (Q.val (c.n.mark d))
    (Q.val c.n.r0) (Q.val c.n.h0)
  high : c.n.y ≤ d.z.lo → CheckMoment.Above (Q.val d.l.hi) (Q.val d.a.hi)
    (Q.val c.n.y) (Q.val c.n.ru') (Q.val (upperH c.n))
  bracket : c.n.bracket.Valid (Q.val d.l.hi) (Q.val d.a.hi) (Q.val c.n.y)
  prof : c.prof.Holds ((d.band hd).prof (c.n.cell d) c.n.bracket)
  neg : c.neg.Holds ((d.band hd).neg (c.n.cell d))
  late : c.late.Holds ((d.band hd).late (c.n.cell d))
  cost : c.C.Holds (CheckMoment.cost (Q.val d.q) (Q.val d.a.lo) (Q.val c.n.ru')
      (Q.val (upperH c.n)))

def accept (d : Box) (b : Bin) (f : ℤ → ℤ) (c : Coeff) (B : ℤ) : Bool :=
  decide (margin + (fee d b c.n c.prof c.neg c.late).hi ≤ f c.n.x + B)

variable {hd : d.ok = true} {f : ℤ → ℤ}

private theorem test {c : Coeff} {B : ℤ} (hb : b.ok d = true)
    (hl : d.l.Holds l) (hk : b.k.Holds k)
    (hf : ∀ x : ℤ, 0 ≤ x → Q.val (f x) ≤ t.line l a (cap l a z) G k true (Q.val x))
    (hc : c.Valid d hd) (ho : accept d b f c B = true) :
    CheckMoment.Test (d.band hd) (Q.val d.z.lo) (Q.val d.q) (Q.val b.p) l a z G k t
      (c.n.cell d) c.n.bracket (Q.val c.n.r0) (Q.val c.n.h0)
      (Q.val c.n.ru') (Q.val (upperH c.n)) (Q.val B) (Q.val (update d b c.n c.C B)) := by
  have hw := hc.basic
  simp only [Node.basic,decide_eq_true_eq] at hw
  obtain ⟨hxy,hq,hr,hr',hh,hh',hu,hv⟩ := hw
  refine ⟨Q.val_le.mpr hxy,⟨zero_le_val hq,(Q.val_min _ _).le⟩,hc.low,
    ⟨zero_le_val hr,val_le_one hr'⟩,⟨Q.val_le.mpr hh,val_le_one hh'⟩,
    ?_,?_,fun h => hc.high (Q.val_le.mp h),hc.bracket,?_,update_le hd hb hc.cost hxy B⟩
  · have hh := Q.val_le.mpr hu
    rw [Q.val_add,val_sub] at hh
    exact hh
  · have hh := Q.val_le.mpr hv
    rw [Q.val_max,Q.val_add,val_sub] at hh
    exact hh
  · have hi := Q.val_le.mpr (of_decide_eq_true ho)
    rw [Q.val_add,Q.val_add,margin_val] at hi
    have hh := fee_sound hd hb hl hk hc.prof hc.neg hc.late
    exact le_sub_iff_add_le.mpr ((add_le_add le_rfl hh.2).trans
      (hi.trans (add_le_add (hf _ (hq.trans (min_le_left _ _))) le_rfl)))

/-- Nodes are supplied in increasing order of mark. Evaluation starts
at the right endpoint, so each score sees only credit already earned. -/
def run (d : Box) (b : Bin) (f : ℤ → ℤ) : List Coeff → Option (ℤ × ℤ)
  | [] => some (Q.scale,0)
  | c::cs => do
    let (y,B) ← run d b f cs
    if c.n.y == y && accept d b f c B then
      some (c.n.x,update d b c.n c.C B)
    else none

private theorem run_sound (hb : b.ok d = true)
    (hl : d.l.Holds l) (hk : b.k.Holds k)
    (hf : ∀ x : ℤ, 0 ≤ x → Q.val (f x) ≤ t.line l a (cap l a z) G k true (Q.val x))
    {cs : List Coeff} (hc : ∀ c ∈ cs, c.Valid d hd)
    {x B : ℤ} (ho : run d b f cs = some (x,B)) :
    (x = Q.scale ∧ B = 0) ∨ CheckMoment.Trial (d.band hd) (Q.val d.z.lo)
      (Q.val d.q) (Q.val b.p) l a z G k t (Q.val x) (Q.val B) := by
  induction cs generalizing x B with
  | nil =>
    simp only [run,Option.some.injEq,Prod.mk.injEq] at ho
    exact .inl ⟨ho.1.symm,ho.2.symm⟩
  | cons c cs ih =>
    rw [run] at ho
    cases hs : run d b f cs with
    | none => simp [hs] at ho
    | some p =>
      obtain ⟨y,C⟩ := p
      simp only [hs,Option.bind_eq_bind,Option.bind_some] at ho
      split at ho
      next h =>
        simp only [Bool.and_eq_true,beq_iff_eq] at h
        simp only [Option.some.injEq,Prod.mk.injEq] at ho
        obtain ⟨rfl,rfl⟩ := ho
        right
        have ht := test hb hl hk hf (hc c (List.mem_cons_self ..)) h.2
        rcases ih (fun v hv => hc v (List.mem_cons_of_mem _ hv)) hs with he|ha
        · rw [he.2] at ht ⊢
          rw [Q.val_zero] at ht
          have hh : (c.n.cell d).hi = 1 := (congrArg Q.val (h.1.trans he.1)).trans Q.val_scale
          exact .last _ _ _ _ _ _ _ hh ht
        · rw [← h.1] at ha
          exact .step _ _ _ _ _ _ _ _ ha ht
      simp at ho

def passes (d : Box) (b : Bin) (f : ℤ → ℤ) (cs : List Coeff) : Bool :=
  match run d b f cs with
  | some (x,_) => x == 0
  | none => false

theorem passes_sound (hb : b.ok d = true)
    (hl : d.l.Holds l) (hk : b.k.Holds k)
    (hf : ∀ x : ℤ, 0 ≤ x → Q.val (f x) ≤ t.line l a (cap l a z) G k true (Q.val x))
    {cs : List Coeff} (hc : ∀ c ∈ cs, c.Valid d hd)
    (ho : passes d b f cs = true) :
    ∃ B, CheckMoment.Trial (d.band hd) (Q.val d.z.lo)
      (Q.val d.q) (Q.val b.p) l a z G k t 0 B := by
  unfold passes at ho
  cases hs : run d b f cs with
  | none => simp [hs] at ho
  | some p =>
    obtain ⟨x,B⟩ := p
    simp only [hs,beq_iff_eq] at ho
    subst x
    rcases run_sound hb hl hk hf hc hs with h|h
    · exact False.elim ((by decide : (0:ℤ) ≠ Q.scale) h.1)
    rw [Q.val_zero] at h
    exact ⟨_,h⟩

end Sharp.Fixed.Cert
