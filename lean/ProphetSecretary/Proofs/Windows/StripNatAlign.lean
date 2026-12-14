module

public import ProphetSecretary.Proofs.Windows.StripNatPrefix
public import ProphetSecretary.Proofs.Windows.StripNatExtension
public import ProphetSecretary.Proofs.Windows.StripNatTime
import Mathlib.Tactic.Ring

/-! A block and the next one use the same interpolated values on their
common probability grid. Above the next cap, the factor is constant and
the amount follows exactly the affine extension in the integer recurrence. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.NatControl.Band
open Set Integer
variable {b p : Band} {m k : ℕ} {a : Test} {j : ℕ}

theorem shared_read (hl : b.Linked (some p)) (g : Grid p k) (w : ℝ) :
    (b.read w k).tail = (p.read w k).top ∧ (b.read w k).g = (p.read w k).f := by
  induction g with
  | start => simp only [read]; exact (same hl (Nat.zero_le _)).2.2
  | @step i _ hs _ hf ih =>
    have hc := same hl hs
    rw [read,read, hc.2.1 (by omega),ite_eq_left hf,ite_eq_left hf,
      same_pos hl (by omega : i ≤ p.n)]
    split
    · exact ih
    · exact hc.2.2
  | @strip i _ t ih =>
    have h := same hl t.stop
    have hu := t.stop
    have hl₀ : i ≤ p.n := by omega
    have hl₁ : i+1 ≤ p.n := by omega
    have hf : p.right (i+2) ≠ 0 := by rw [t.second]; decide
    rw [read, h.2.1 (by omega),ite_eq_right hf,read,ite_eq_right hf,
      Nat.add_sub_cancel,same_pos hl hl₀]
    split
    · exact ih
    · unfold atProb
      rw [same_pos hl hl₀, same_pos hl hl₁, same_pos hl t.stop]
      have h₀ := (same hl hl₀).2.2
      have h₁ := (same hl hl₁).2.2
      exact sample_agree h₀.1 h₁.1 h.2.2.1 h₀.2 h₁.2 h.2.2.2

def Affine (b : Band) (m : ℕ) (A G : ℝ) : Prop :=
  ∀ r, m ≤ r → r ≤ b.n →
    (b.column r).tail = A-(b.pos r-b.pos m)*weight b.h*G ∧ (b.column r).g = G

theorem affine_of_link (hl : b.Linked (some p)) :
    b.Affine p.n (p.column p.n).top (p.column p.n).f := by
  intro r hr hr'
  rcases hr.eq_or_lt with rfl|hs
  · simpa only [sub_self,zero_mul,sub_zero] using (same hl (le_refl p.n)).2.2
  have hh := hl.2.2.2 r hr'
  rw [Matches,ite_eq_right hs.not_ge] at hh
  rw [same_pos hl le_rfl]
  exact ⟨hh.2.2,hh.2.1⟩

theorem affine_read {A G : ℝ} (hn : a.n = 1000)
    (v : b.Valid) (gm : Grid b m) (g : Grid b k)
    (ha : b.Affine m A G) (hm : b.pos m < a.u j) (hk : a.u j ≤ b.pos k) :
    (b.read (a.u j) k).tail = A-(a.u j-b.pos m)*weight b.h*G ∧
    (b.read (a.u j) k).g = G := by
  have hmk : m < k := by
    by_contra! h
    exact hm.not_ge (hk.trans (pos_mono v h gm.limit))
  induction g with
  | start => omega
  | @step r prev stop dx hf ih =>
    rw [read,ite_eq_left hf]
    split
    next hx =>
      exact ih hx (by
        by_contra! h
        exact hm.not_ge (hx.trans (pos_mono v h gm.limit)))
    next hx =>
      have h₁ := (compare_grid hn).mp hk
      have h₂ := mt (compare_grid hn).mpr hx
      have := prev.even
      have hw : a.u j = b.pos (r+1) :=
        le_antisymm hk ((compare_pos hn).mpr (by omega))
      rw [hw]
      exact ha _ hmk.le stop
  | @strip r prev t ih =>
    have hr : m ≤ r := by
      have ne : m ≠ r+1 := by rintro rfl; exact prev.not_mid t.first gm
      omega
    by_cases hw : a.u j ≤ b.pos r
    · rw [read,ite_eq_right (by rw [t.second]; decide),Nat.add_sub_cancel,ite_eq_left hw]
      exact ih hw (by
        by_contra! h
        exact hm.not_ge (hw.trans (pos_mono v h gm.limit)))
    have hh := (lt_of_not_ge hw).le
    rw [t.read_eq prev v hh]
    obtain ⟨hlt,hle,hmid⟩ := t.bounds v
    have hs := t.stop
    have h₀ := ha r hr prev.limit
    have h₁ := ha (r+1) (by omega) (by omega)
    have h₂ := ha (r+2) hmk.le hs
    exact sample_extension hlt hle hmid ⟨hh,hk⟩ h₀.1 h₁.1 h₂.1 h₀.2 h₁.2 h₂.2

/-- Above the cap interpolate the amount at the incoming weight, so
the adjusted potential is constant there. -/
def values (w : ℝ) (b : Band) (t : ℝ) : ℝ × ℝ :=
  if w ≤ b.pos b.n then
    ((b.read w b.n).amount t,(b.read w b.n).factor t)
  else
    let r := b.column b.n
    (r.amount t - (w-b.pos b.n)*line t (weight b.h) (weight b.l)*r.factor t,r.factor t)

theorem agree (hn : a.n = 1000) (hl : b.Linked (some p))
    (v : b.Valid) (gb : Grid b b.n) (gp : Grid p p.n) (j : ℕ) :
    values (a.u j) b 0 = values (a.u j) p 1 := by
  have ge := gp.transfer hl
  have hp := same_pos hl (le_refl p.n)
  have he := hl.2.1
  have hz : p.pos p.n ≤ b.pos b.n := hp ▸ pos_mono v ge.limit le_rfl
  by_cases hw : a.u j ≤ p.pos p.n
  · rw [values,values,ite_eq_left (hw.trans hz),ite_eq_left hw,
        ge.prefix gb v ge.limit (hw.trans hp.ge)]
    obtain ⟨h₁,h₂⟩ := shared_read hl gp (a.u j)
    simp [Column.amount,Column.factor,line,h₁,h₂]
  have ha := affine_of_link hl
  rw [values,values,ite_eq_right hw]
  by_cases hx : a.u j ≤ b.pos b.n
  · obtain ⟨h₁,h₂⟩ := affine_read hn v ge gb ha (hp.trans_lt (lt_of_not_ge hw)) hx
    rw [ite_eq_left hx]
    simp [Column.amount,Column.factor,line,h₁,h₂,hp,he]
  · have hc := ha b.n ge.limit le_rfl
    rw [ite_eq_right hx]
    simp [Column.amount,Column.factor,line,hc.1,hc.2,hp,he]
    ring

theorem terminal (hn : a.n = 1000) (hl : b.Linked none)
    (v : b.Valid) (gb : Grid b b.n) (j : ℕ) : values (a.u j) b 0 = (0,0) := by
  have ha : b.Affine 0 0 0 := by
    intro k _ hk
    simpa using hl.2 k hk
  unfold values
  split
  next hx =>
    by_cases hw : a.u j ≤ b.pos 0
    · simp [read_left gb hw,column_zero,Column.amount,Column.factor,line]
    obtain ⟨h₁,h₂⟩ := affine_read hn v .start gb ha (lt_of_not_ge hw) hx
    simp [Column.amount,Column.factor,line,h₁,h₂]
  next =>
    obtain ⟨ht,hg⟩ := hl.2 _ le_rfl
    simp [Column.amount,Column.factor,line,ht,hg]

end Sharp.Windows.StripDP.NatControl.Band
