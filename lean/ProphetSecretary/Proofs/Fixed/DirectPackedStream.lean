module

public import ProphetSecretary.Proofs.Fixed.DirectPackedRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each stream pairs prices with packed weights in reverse midpoint order.
Stopping at the first small price is safe even if later prices are larger:
the omitted contributions to the reference sum are nonnegative. -/

@[expose] public section
namespace Sharp.Fixed.Cert.Direct.PackedRank
open IID.Middle PackedOrder Sweep

structure Stream where
  amount : ℕ
  mass : ℕ
  prices : List ℕ
  weights : List ℕ

def walk (x : ℕ) : List ℕ → List ℕ → ℕ → ℕ → Stream
  | y::ys, w::ws, a, b =>
    if x < y then walk x ys ws (a+y*w) (b+w) else ⟨a,b,y::ys,w::ws⟩
  | _, _, a, b => ⟨a,b,[],[]⟩

def Stream.next (s : Stream) (x : ℕ) := walk x s.prices s.weights s.amount s.mass

def gain (ts : List Tag) (r : Q) (x : ℕ) :=
  ((ts.map (Tag.probe r)).map (Probe.gain x)).sum

inductive Aligned (n : ℕ) (ρ : ℕ → Q) : List ℕ → List ℕ → List Tag → Prop
  | nil : Aligned n ρ [] [] []
  | cons {y : ℕ} {w : ℕ → ℕ} {p : Tag} {ys ws ts}
      (hy : y ≤ S) (hp : (y:ℤ) ≤ max 0 p.y)
      (hw : ∀ j < n, w j ≤ S ∧ (w j:ℤ) ≤ (p.probe (ρ j)).w)
      (tail : Aligned n ρ ys ws ts) :
      Aligned n ρ (y::ys) (pack (2^320) n w::ws) (p::ts)

/-- The accumulated intercept and slope have a per-rank interpretation.
The first inequality reserves enough space for every remaining term.
The last two apply to the current mark and every smaller mark. -/
def Valid (n : ℕ) (ρ : ℕ → Q) (orig : List Tag) (x : ℕ) (s : Stream) : Prop :=
  ∃ (ts : List Tag) (a b : ℕ → ℕ),
    Aligned n ρ s.prices s.weights ts ∧
    s.amount = pack (2^320) n a ∧ s.mass = pack (2^320) n b ∧
    ∀ j < n, a j + ts.length * (S*S) ≤ orig.length * (S*S) ∧
      ∀ z ≤ x, b j * z ≤ a j ∧
        (a j:ℤ) - b j * (z:ℤ) + gain ts (ρ j) z ≤ gain orig (ρ j) z

variable {n x : ℕ} {ρ : ℕ → Q} {orig : List Tag}

private theorem pack_zero (n : ℕ) : pack (2^320) n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih, mul_zero, zero_add]

theorem Aligned.start {ys ws : List ℕ} (h : Aligned n ρ ys ws orig) (x : ℕ) :
    Valid n ρ orig x ⟨0,0,ys,ws⟩ := by
  refine ⟨orig, fun _ => 0, fun _ => 0, h, (pack_zero _).symm, (pack_zero _).symm, ?_⟩
  simp

theorem Valid.lower {s : Stream} {z : ℕ} (h : Valid n ρ orig x s) (hz : z ≤ x) :
    Valid n ρ orig z s := by
  obtain ⟨ts,a,b,ht,ha,hb,hv⟩ := h
  exact ⟨ts,a,b,ht,ha,hb,fun j hj => ⟨(hv j hj).1,
    fun y hy => (hv j hj).2 y (hy.trans hz)⟩⟩

private theorem one_le {p : Tag} {r : Q} {y w z : ℕ}
    (hp : (y:ℤ) ≤ max 0 p.y) (hw : (w:ℤ) ≤ (p.probe r).w) (hz : z < y) :
    (w:ℤ) * ((y:ℤ)-z) ≤ Probe.gain z (p.probe r) := by
  have hh : (y:ℤ) ≤ (p.probe r).y := by
    change (y:ℤ) ≤ p.y
    omega
  exact (mul_le_mul hw (sub_le_sub hh le_rfl) (by omega) (by omega)).trans
    (le_max_right _ _)

theorem walk_valid {ys ws : List ℕ} {A B : ℕ} (h : Valid n ρ orig x ⟨A,B,ys,ws⟩) :
    Valid n ρ orig x (walk x ys ws A B) := by
  induction ys generalizing ws A B with
  | nil =>
    obtain ⟨ts,a,b,ht,ha,hb,hv⟩ := h
    cases ht
    exact ⟨[],a,b,.nil,ha,hb,hv⟩
  | cons y ys ih =>
    obtain ⟨ts,a,b,ht,ha,hb,hv⟩ := h
    cases ht with
    | @cons _ w p _ tail rest hy hp hw hal =>
      rw [walk]
      split
      next hx =>
        apply ih
        refine ⟨rest,fun j => a j + y*w j,fun j => b j + w j,hal,?_,?_,?_⟩
        · change A + _ = _
          change A = _ at ha
          rw [ha,pack_mul,pack_add]
        · change B + _ = _
          change B = _ at hb
          rw [hb,pack_add]
        intro j hj
        dsimp only
        obtain ⟨hsize,hgain⟩ := hv j hj
        obtain ⟨hw',hw''⟩ := hw j hj
        constructor
        · rw [List.length_cons,Nat.succ_mul] at hsize
          have := Nat.mul_le_mul hy hw'
          omega
        intro z hz
        obtain ⟨hpos,hv'⟩ := hgain z hz
        constructor
        · rw [add_mul,mul_comm (w j)]
          exact Nat.add_le_add hpos (Nat.mul_le_mul_right _ (hz.trans hx.le))
        have hterm := one_le hp hw'' (hz.trans_lt hx)
        rw [show gain (p::rest) (ρ j) z =
          Probe.gain z (p.probe (ρ j)) + gain rest (ρ j) z by simp [gain]] at hv'
        push_cast
        linarith only [hv',hterm]
      next => exact ⟨p::rest,a,b,.cons hy hp hw hal,ha,hb,hv⟩

theorem Valid.next {s : Stream} (h : Valid n ρ orig x s) :
    Valid n ρ orig x (s.next x) := walk_valid h

def raw (u v : Stream) (x : ℕ) := u.amount+v.amount-(u.mass+v.mass)*x

private theorem gain_nonneg (ts : List Tag) (r : Q) (x : ℕ) : 0 ≤ gain ts r x := by
  induction ts with
  | nil => simp [gain]
  | cons p ps ih =>
    exact add_nonneg (le_max_left _ _) ih

private theorem Valid.line {s : Stream} (h : Valid n ρ orig x s) :
    ∃ a : ℕ → ℕ, s.amount = pack (2^320) n a + s.mass * x ∧
      ∀ j < n, a j ≤ orig.length * (S*S) ∧ (a j:ℤ) ≤ gain orig (ρ j) x := by
  obtain ⟨ts,a,b,ht,ha,hb,hv⟩ := h
  refine ⟨fun j => a j - b j * x, ?_, ?_⟩
  · rw [ha,hb,Nat.mul_comm _ x,pack_mul,pack_add]
    apply pack_congr
    intro j hj
    rw [Nat.mul_comm x, Nat.sub_add_cancel ((hv j hj).2 x le_rfl).1]
  intro j hj
  dsimp only
  obtain ⟨hs,hg⟩ := hv j hj
  obtain ⟨hp,hl⟩ := hg x le_rfl
  rw [Int.ofNat_sub hp,Int.natCast_mul]
  have := gain_nonneg ts (ρ j) x
  omega

open Table

def streamTags (f : ℤ → ℤ → ℤ → Tag) (l a : ℤ) (m : ℕ) :=
  ((List.range m).map (stamp m)).reverse.map (f l a)

/-- Every field of the computed raw sum is nonnegative, bounded by the
two streams' maximum total, and no larger than the original gain sum. -/
theorem raw_le {u v : Stream} {l a : ℤ} {m : ℕ}
    (hu : Valid n ρ (streamTags Sweep.first l a m) x u)
    (hv : Valid n ρ (streamTags Sweep.second l a m) x v) :
    ∃ f : ℕ → ℕ, raw u v x = pack (2^320) n f ∧
      ∀ j < n, f j ≤ 2*(m*(S*S)) ∧ (f j:ℤ) ≤ gain (order l a m) (ρ j) x := by
  obtain ⟨f,hf,h₁⟩ := hu.line
  obtain ⟨g,hg,h₂⟩ := hv.line
  refine ⟨fun j => f j + g j, ?_, ?_⟩
  · rw [raw,hf,hg,← pack_add,add_mul]
    omega
  intro j hj
  obtain ⟨hf',hl⟩ := h₁ j hj
  obtain ⟨hg',hr⟩ := h₂ j hj
  simp only [streamTags,List.length_map,List.length_reverse,List.length_range] at hf' hg'
  constructor
  · rw [two_mul]
    exact Nat.add_le_add hf' hg'
  · have e := combine_perm (2*m) (streamTags Sweep.first l a m) (streamTags Sweep.second l a m)
    have he := ((e.map (Tag.probe (ρ j))).map (Probe.gain x)).sum_eq
    change gain (order l a m) (ρ j) x = _ at he
    rw [he,List.map_append,List.map_append,List.sum_append,Int.natCast_add]
    exact add_le_add hl hr

end Sharp.Fixed.Cert.Direct.PackedRank
