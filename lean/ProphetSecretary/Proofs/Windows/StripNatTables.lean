module

public import ProphetSecretary.Proofs.Windows.StripNatAlign
public import ProphetSecretary.Proofs.Windows.StripAssemble
import Mathlib.Tactic.Ring

/-! Construct the potential tables used by the window theorem. A cost
certificate need only bound the fee at permitted probabilities, after
the charge interpolation and before the vertical recurrence. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.NatControl
open Set Integer
namespace Band

def readFee (b : Band) (w : ℝ) : ℕ → Fee
  | 0 => b.fee 0
  | k+1 =>
      if b.right (k+1) = 0 then
        if w ≤ b.pos k then readFee b w k else b.fee (k+1)
      else if w ≤ b.pos (k-1) then readFee b w (k-1) else b.chargeAt (k-1) w
termination_by n => n

variable {b : Band} {k : ℕ} {a : Test} {i j : ℕ}

theorem checked (g : Grid b k) (v : b.Valid) (hn : a.n = 1000)
    (hj : 0 < j) (hw : a.u j ≤ b.pos k) :
    Checked b.s (weight b.B) (a.u j) (b.read (a.u j) k) (b.readFee (a.u j) k) := by
  induction g with
  | start =>
    have := (compare_grid hn).mp hw
    simp [knot] at this
    omega
  | @step p prev stop dx hf ih =>
    rw [read,readFee,ite_eq_left hf,ite_eq_left hf]
    by_cases h : a.u j ≤ b.pos p
    · rw [ite_eq_left h,ite_eq_left h]
      exact ih h
    have hu := (compare_grid hn).mp hw
    have hl := mt (compare_grid hn).mpr h
    have := prev.even
    have he := le_antisymm hw ((compare_pos hn).mpr (by omega))
    rw [ite_eq_right h,ite_eq_right h, he]
    exact .knot (v.down (p+1) (by omega) stop)
  | @strip p prev h ih =>
    have hf : b.right (p+2) ≠ 0 := by rw [h.second]; decide
    rw [read,readFee,ite_eq_right hf,ite_eq_right hf,Nat.add_sub_cancel]
    split
    next hx => exact ih hx
    next hx => exact h.checked v ⟨le_of_not_ge hx,hw⟩

theorem at_zero (g : Grid b b.n) (v : b.Valid) (t : ℝ) :
    values 0 b t = (0,0) := by
  have hx : 0 ≤ b.pos b.n := (pos_zero b).symm.trans_le (pos_mono v (Nat.zero_le _) le_rfl)
  rw [values,ite_eq_left hx, read_left g (pos_zero b).ge,column_zero]
  simp [Column.amount,Column.factor,line]

theorem at_one (g : Grid b b.n) (v : b.Valid) (hl : b.l = 0) :
    (values 1 b 1).1 = (b.column b.n).top := by
  have h : b.pos b.n ≤ 1 := by
    have hh : (b.knot b.n:ℝ) ≤ 2000 := by exact_mod_cast (v.order _ v.nonempty le_rfl).2.1
    simp only [pos,Integer.prob,Int.cast_natCast]
    linarith
  rw [values]
  split
  next hw =>
    have he := le_antisymm hw h
    rw [show b.read 1 b.n = b.column b.n by rw [he,read_end g v]]
    simp [Column.amount,line]
  next => simp [Column.amount,weight,hl,line]

theorem across (g : Grid b b.n) (v : b.Valid) (hn : a.n = 1000)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : b.s = 1 → t = 1)
    (hb : a.earlier i = line t (weight b.h) (weight b.l))
    {A F : Table}
    (hp : ∀ l, (A i l,F i l) = values (a.u l) b t) : Across a A F i j := by
  have hA (l) := congrArg Prod.fst (hp l)
  have hF (l) := congrArg Prod.snd (hp l)
  simp only at hA hF
  by_cases hw : 2*(j+1) ≤ b.knot b.n
  · have hx : a.u j ≤ b.pos b.n := (compare_grid hn).mpr (by omega)
    have hy : a.u (j+1) ≤ b.pos b.n := (compare_grid hn).mpr hw
    apply along g v hn ht hs hb hw
    · simp [point,hA,hF,values,hx,Column.eval]
    · simp [point,hA,hF,values,hy,Column.eval]
  have hev := g.even
  have h₀ : b.pos b.n ≤ a.u j := (compare_pos hn).mpr (by omega)
  have h₁ := mt (compare_grid hn).mp hw
  have ext (m : ℕ) (hl : b.pos b.n ≤ a.u m) :
      values (a.u m) b t = ((b.column b.n).amount t -
        (a.u m-b.pos b.n)*a.earlier i*(b.column b.n).factor t,(b.column b.n).factor t) := by
    rcases hl.eq_or_lt with he|hs'
    · simp [← he,values,read_end g v]
    · rw [values,ite_eq_right hs'.not_ge,hb]
  have h₂ : b.pos b.n ≤ a.u (j+1) := le_of_not_ge h₁
  apply Across.above
  · rw [hA (j+1),hA j,hF j,ext _ h₀,ext _ h₂]
    dsimp
    ring
  · rw [hF (j+1),hF j,ext _ h₀,ext _ h₂]

end Band

variable {bound : ℤ} {e i : ℕ} {a : Test} {bs : List Band} {later : Option Band}

theorem Run.grids (hr : Run bound e later bs) (hc : ∀ b ∈ bs, b.gridOK b.n = true)
    (hn : a.n = 1000) (j : ℕ) (hp : ∀ p, later = some p → p.Grid p.n) :
    Aligned (Band.values (a.u j)) (0,0) later bs := by
  induction hr with
  | initial => trivial
  | @step e p b bs hv hk _ _ ih =>
    have g := Band.grid_of_ok le_rfl (hc _ List.mem_cons_self)
    refine ⟨?_,ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)) ?_⟩
    · cases p with
      | none => exact Band.terminal hn hk hv g j
      | some p => exact Band.agree hn hk hv g (hp p rfl) j
    · rintro d hd
      cases hd
      exact g

theorem Run.valid (hr : Run bound e later bs) : ∀ b ∈ bs, b.Valid := by
  induction hr with
  | initial => simp
  | step hv _ _ _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hm
    · exact hv
    · exact ih d hm

end Sharp.Windows.StripDP.NatControl
