module

public import ProphetSecretary.Proofs.Windows.StripNatTables
public import ProphetSecretary.Proofs.Windows.StripNatWeights
import Mathlib.Tactic.NormNum

/-! The two tables witnessing Controls on runs without a forced prefix.
Coverage is checked at half-grid knots. All costs refer to the actual test. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.NatControl
open Integer

def Prices (a : Test) (D : Bool) (bs : List Band) : Prop :=
  ∀ i < a.m, ∀ u, lookup a.m i bs = some u →
    ∀ j, 0 < j → a.permit D i j →
      let c := u.b.readFee (a.u j) u.b.n
      a.u j ≤ u.b.pos u.b.n ∧
      a.charge D i j ≤ line u.v c.first c.last ∧
      c.credit ≤ u.b.s*(1-a.u j)*a.debit i j

variable {a : Test} {bound : ℤ} {D : Bool} {bs : List Band}

theorem Run.controls (hm : a.m = 4000) (hn : a.n = 1000)
    (hr : Run bound a.m none bs) (hw : Weights a a.m bs)
    (hg : ∀ b ∈ bs, b.gridOK b.n = true) (hc : Prices a D bs) :
    Strip.Controls a D ((bound : ℝ)/10^9) := by
  let V := fun i j => trace (Band.values (a.u j)) (0,0) none a.m bs i
  let A : Table := fun i j => (V i j).1
  let F : Table := fun i j => (V i j).2
  have here {i : ℕ} {u : Tick} (hu : lookup a.m i bs = some u) (j : ℕ) :
      (A i j,F i j) = Band.values (a.u j) u.b u.t := trace_here hu
  have grid (b) (h : b ∈ bs) := Band.grid_of_ok le_rfl (hg b h)
  refine ⟨0,A,F,Nat.zero_le _,fun _ hi => False.elim (Nat.not_lt_zero _ hi),?_,?_,?_,?_,?_⟩
  · intro j _
    have ht : V a.m j = (0,0) := trace_end
    simp [A,F,ht]
  · intro i hi
    rcases (Finset.mem_Icc.mp hi).2.eq_or_lt with rfl|hlt
    · have ht : V a.m 0 = (0,0) := trace_end
      simp [A,F,ht]
    obtain ⟨u,hu,hb,hp⟩ := hr.cell hw hlt
    have hz := here hu 0
    rw [show a.u 0 = 0 by simp [Test.u], Band.at_zero (grid _ hb) hp.valid] at hz
    exact Prod.mk.inj hz
  · intro i hi j hj hp
    have ht := (Finset.mem_Ico.mp hi).2
    obtain ⟨u,hu,hb,hv⟩ := hr.cell hw ht
    obtain ⟨hwj,hcharge,hdebit⟩ := hc i ht u hu j hj hp
    have h₀ := here hu j
    have h₁ : (A (i+1) j,F (i+1) j) = Band.values (a.u j) u.b u.next :=
      hr.trace_next (hr.grids hg hn j (by simp)) ht hu
    rw [Band.values,ite_eq_left hwj] at h₀ h₁
    exact ⟨_,_,_,_,_,_,_,⟨hv.pos,hv.bounds,hcharge,hdebit,(Prod.mk.inj h₀).1,(Prod.mk.inj h₁).1,
      (Prod.mk.inj h₀).2,(Prod.mk.inj h₁).2⟩,
      Band.checked (grid _ hb) hv.valid hn hj hwj⟩
  · intro i hi j _
    obtain ⟨u,hu,hb,hv⟩ := hr.cell hw (Finset.mem_Ico.mp hi).2
    exact Band.across (grid _ hb) hv.valid hn hv.unit hv.single hv.earlier (here hu)
  · obtain ⟨b,hb,hu,hl,hcost⟩ := hr.first (by omega)
    have h := here hu a.n
    have v := hr.valid b hb
    rw [show a.u a.n = 1 by norm_num [Test.u,hn], Tick.start v] at h
    have ha := (congrArg Prod.fst h).trans (Band.at_one (grid _ hb) v hl)
    change A 0 a.n = _ at ha
    simpa [accumulated,ha,hm] using hcost

end Sharp.Windows.StripDP.NatControl
