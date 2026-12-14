module

public import ProphetSecretary.Proofs.Prices.BoxFast
public import ProphetSecretary.Proofs.Prices.BoxQuadratic
public import ProphetSecretary.Proofs.Prices.BoxRanges
public import ProphetSecretary.Proofs.Prices.BoxSplit
public import ProphetSecretary.Proofs.Prices.ChordStep

/-! Replay only the rounds used by successful leaves. At an internal node
both children carry the result of one round on the parent. Packed data
select the number of rounds or a split and the length of the left subtree.
No validity of the supplied data is assumed. -/
@[expose] public section
namespace Sharp.Prices.Cert

def State.inter (s t : State) : State :=
  ⟨max s.r t.r,max s.area t.area,min s.M t.M,min s.V t.V,min s.K t.K⟩

theorem State.Bounds.inter {s t : State} {u : Data} (hs : s.Bounds u) (ht : t.Bounds u) :
    (s.inter t).Bounds u := by
  constructor <;> simp only [State.inter,val_max,val_min]
  · exact max_le hs.r ht.r
  · exact max_le hs.I ht.I
  · exact le_min hs.M ht.M
  · exact le_min hs.V ht.V
  · exact le_min hs.K ht.K

namespace Box
variable (b : Box)

def fail (s : State) : Bool :=
  decide (b.D < dn c₀ b.q) || decide (b.impossible s) || decide (b.badRange s)

def finish (s : State) : Bool :=
  b.fail s || decide (b.quadratic s) || b.quickMoment s || b.quickContact s ||
    decide (b.impossible (b.advance s))

def check : ℕ → State → Bool
  | 0, s => b.fail s
  | 1, s => b.finish (b.move s)
  | n+2, s => check (n+1) (b.advance (b.move s))

def carry (s : State) : State := b.advance (b.move (b.start.inter s))

end Box

structure Node where
  box : Box
  state : State

namespace Node
-- The archive visits the upper half first. Left and right here refer to
-- the order in the packed tree, while Box.split returns the lower half first.
def left (p : Node) : Node := ⟨p.box.split.2,p.box.carry p.state⟩
def right (p : Node) : Node := ⟨p.box.split.1,p.box.carry p.state⟩
def initial : Node := ⟨Box.initial,Box.initial.start⟩

def addr : ℕ → ℕ → Node
  | 0, _ => initial
  | n+1, i =>
    let p := addr n (i/2)
    if i%2 = 0 then p.left else p.right

def replay : ℕ → Node → ℕ → Bool
  | 0, _, _ => false
  | n+1, p, w =>
    let code := w &&& 65535
    if code < 32 then p.box.check code (p.box.start.inter p.state)
    else
      let k := (code-32)*16
      replay n p.left ((w >>> 16) &&& ((1 <<< k)-1)) &&
        replay n p.right (w >>> (16+k))

def Excluded (p : Node) : Prop :=
  ∀ u : Data, u.ranges → u.scalars → u.densities → u.trials →
    p.box.Contains u → p.state.Bounds u → False

theorem branch {p : Node} (hl : p.left.Excluded) (hr : p.right.Excluded) : p.Excluded := by
  intro u h hc hd ht hb hs
  have hh : (p.box.carry p.state).Bounds u :=
    (((hb.start h hc).inter hs).move hb h hc).advance hb h hc hd
  rcases hb.split with hu|hu
  · exact hr u h hc hd ht hu hh
  · exact hl u h hc hd ht hu hh

variable {b : Box} {s : State} {u : Data}
variable (hb : b.Contains u) (h : u.ranges) (hc : u.scalars) (hd : u.densities) (ht : u.trials)

include hb h hc in
private theorem no_fail (hs : s.Bounds u) : b.fail s ≠ true := by
  intro hp
  simp only [Box.fail,Bool.or_eq_true,decide_eq_true_eq] at hp
  rcases hp with ((he|he)|he)
  · exact he.not_ge (val_le.mp ((dn_of val_c₀.le hb.q).trans
      ((mul_le_mul_of_nonneg_right h.2.1.1 u.q_pos.le).trans (h.gq.trans hb.d.2))))
  · exact hs.possible hb h hc he
  · exact hs.no_badRange hb h hc he

include hb h hc hd ht in
private theorem no_finish (hs : s.Bounds u) : b.finish s ≠ true := by
  intro hp
  simp only [Box.finish,Bool.or_eq_true,decide_eq_true_eq] at hp
  rcases hp with ((((he|he)|he)|he)|he)
  · exact no_fail hb h hc hs he
  · exact hs.no_quadratic hb h hc ht he
  · exact hs.no_moment hb h hc (Box.quickMoment_sound he)
  · exact hs.no_contact hb h hc hd ht (Box.quickContact_sound he)
  · exact (hs.advance hb h hc hd).possible hb h hc he

include hb h hc hd ht in
private theorem no_check (hs : s.Bounds u) (n : ℕ) : b.check n s ≠ true := by
  induction n generalizing s with
  | zero => rw [Box.check]; exact no_fail hb h hc hs
  | succ n ih =>
    cases n with
    | zero => rw [Box.check]; exact no_finish hb h hc hd ht (hs.move hb h hc)
    | succ n => rw [Box.check]; exact ih ((hs.move hb h hc).advance hb h hc hd)

theorem replay_sound {p : Node} {fuel w : ℕ} (hpass : replay fuel p w = true) :
    p.Excluded := by
  induction fuel generalizing p w with
  | zero => simp [replay] at hpass
  | succ n ih =>
    rw [replay] at hpass
    dsimp only at hpass
    split at hpass
    · intro u h hc hd ht hb hs
      exact no_check hb h hc hd ht ((hb.start h hc).inter hs) _ hpass
    · rw [Bool.and_eq_true] at hpass
      exact branch (ih hpass.1) (ih hpass.2)

theorem join (n i : ℕ) (hl : (addr (n+1) (2*i)).Excluded)
    (hr : (addr (n+1) (2*i+1)).Excluded) : (addr n i).Excluded := by
  rw [addr,show 2*i/2 = i by omega,show 2*i%2 = 0 by omega,ite_eq_left rfl] at hl
  rw [addr,show (2*i+1)/2 = i by omega,ite_eq_right (by omega)] at hr
  exact branch hl hr

theorem of_root (he : (addr 0 0).Excluded) (u : Data)
    (h : u.ranges) (hc : u.scalars) (hd : u.densities) (ht : u.trials) : False :=
  he u h hc hd ht (Box.initial_contains h) ((Box.initial_contains h).start h hc)

end Node
end Sharp.Prices.Cert
