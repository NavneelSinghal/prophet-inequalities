module

public import ProphetSecretary.Proofs.Windows.StripNatControlLink
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Time coordinates for the backwards list of control blocks. The clock
counts up from zero even though the last block is stored first. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.NatControl
open Integer Set

structure Tick where
  b : Band
  k : ℕ

def Tick.t (u : Tick) : ℝ := ((u.b.s:ℝ)-u.k)/u.b.s
def Tick.next (u : Tick) : ℝ := ((u.b.s:ℝ)-(u.k+1))/u.b.s
def Tick.v (u : Tick) : ℝ := (u.k:ℝ)/((u.b.s:ℝ)-1)

def lookup (e i : ℕ) : List Band → Option Tick
  | [] => none
  | b::bs =>
    if i < e-b.s then lookup (e-b.s) i bs else
    if i < e then some ⟨b,i-(e-b.s)⟩ else none

def Band.increment (b : Band) := weight (↑(b.h-b.B : ℕ))

/-- The only required input-weight comparison is between a single time
cell and the common weight of its block. -/
def Weights (a : Test) (e : ℕ) (bs : List Band) :=
  ∀ i < e, ∀ u, lookup e i bs = some u → a.b i = u.b.increment

def weightsOK (w : ℕ → ℤ) (e : ℕ) : List Band → Bool
  | [] => true
  | b::bs =>
    (List.range' (e-b.s) b.s).all (fun i => decide (w i = (↑(b.h-b.B : ℕ) : ℤ))) &&
    weightsOK w (e-b.s) bs

structure Placed (a : Test) (i : ℕ) (u : Tick) : Prop where
  valid : u.b.Valid
  offset : u.k < u.b.s
  pos : Position u.b.s u.t u.next u.v
  unit : u.t ∈ Icc (0:ℝ) 1
  single : u.b.s = 1 → u.t = 1
  earlier : a.earlier i = line u.t (weight u.b.h) (weight u.b.l)
  bounds : a.earlier i ∈ Icc 0 (weight u.b.B)

variable {b : Band} {bs : List Band} {e i : ℕ} {a : Test} {bound : ℤ} {later : Option Band}

private theorem slopes (hv : b.Valid) (hk : b.Linked later) :
    weight b.h = weight b.l + b.s*b.increment ∧
    weight b.B + b.increment = weight b.h := by
  have hl := hk.1
  have hh : b.B + (b.h-b.B) = b.h := Nat.add_sub_of_le hv.weights.2
  have h₁ := congrArg (fun n : ℕ => weight n) hl
  have h₂ := congrArg (fun n : ℕ => weight n) hh
  simp only [Band.increment,weight] at h₁ h₂ ⊢
  push_cast at h₁ h₂ ⊢
  constructor
  · rw [← h₁]
    ring
  · rw [← h₂]
    ring

private theorem place (hv : b.Valid) (hk : b.Linked later) {k : ℕ} (h : k < b.s)
    (ha : a.earlier i = weight b.l + k*b.increment) : Placed a i ⟨b,k⟩ := by
  have hs : (0:ℝ) < b.s := by exact_mod_cast hv.length
  have hk₀ : (0:ℝ) ≤ k := by positivity
  have hk₁ : (k:ℝ)+1 ≤ b.s := by exact_mod_cast h
  have hw := slopes hv hk
  have hz : 0 ≤ b.increment := by unfold Band.increment weight; positivity
  refine ⟨hv,h,?_,?_,?_,?_,?_⟩
  · simp only [Tick.t,Tick.next,Tick.v]
    refine ⟨hs,?_,?_,?_⟩
    · by_cases h₁ : b.s = 1
      · simp [h₁]
      have h₂ : (1:ℝ) < b.s := by exact_mod_cast (show 1 < b.s by omega)
      exact ⟨div_nonneg hk₀ (by linarith), (div_le_iff₀ (by linarith : 0 < (b.s:ℝ)-1)).mpr
        (by linarith)⟩
    · field_simp
      ring
    · by_cases h₁ : b.s = 1
      · simp [h₁,show k = 0 by omega]
      have h₂ : (1:ℝ) < b.s := by exact_mod_cast (show 1 < b.s by omega)
      have h₃ : 0 < (b.s:ℝ)-1 := by linarith
      field_simp
      ring
  · simp only [Tick.t]
    exact ⟨div_nonneg (by linarith) hs.le,(div_le_iff₀ hs).mpr (by linarith)⟩
  · change b.s = 1 → _
    intro h₁
    simp [Tick.t,h₁,show k = 0 by omega]
  · simp only [Tick.t,line,ha,hw.1]
    field_simp
    ring
  · rw [ha]
    refine ⟨add_nonneg (by unfold weight; positivity) (mul_nonneg hk₀ hz),?_⟩
    change _ ≤ weight b.B
    linarith only [hw.1,hw.2,mul_le_mul_of_nonneg_right hk₁ hz]

private theorem restrictWeights (hw : Weights a e (b::bs)) : Weights a (e-b.s) bs := by
  intro j hj u hu
  apply hw j (by omega) u
  simp [lookup,hj,hu]

private theorem placed (hr : Run bound e later bs) (hw : Weights a e bs) :
    (∀ p, later = some p → a.earlier e = weight p.l) ∧
    ∀ j < e, ∃ u, lookup e j bs = some u ∧ u.b ∈ bs ∧ Placed a j u := by
  induction hr with
  | initial hl _ =>
    constructor
    · intro p hp
      cases hp
      simp [Test.earlier,weight,hl]
    · intro j hj
      omega
  | @step e later b bs hv hk hs rest ih =>
    obtain ⟨start,prev⟩ := ih (restrictWeights hw)
    have sum (k : ℕ) (h : k ≤ b.s) :
        a.earlier (e-b.s+k) = weight b.l + k*b.increment := by
      induction k with
      | zero => simp [start b rfl]
      | succ k ih =>
        have h₁ : e-b.s+k < e := by omega
        have h₂ : a.b (e-b.s+k) = b.increment := by
          apply hw _ h₁ ⟨b,k⟩
          simp [lookup,h₁]
        rw [← Nat.add_assoc,show a.earlier (e-b.s+k+1) =
          a.earlier (e-b.s+k) + a.b (e-b.s+k) from Finset.sum_range_succ _ _,
          ih (by omega),h₂,Nat.cast_succ]
        ring
    constructor
    · intro p hp
      subst later
      have hh := sum b.s le_rfl
      rw [Nat.sub_add_cancel hs,← (slopes hv hk).1,hk.2.1] at hh
      exact hh
    · intro j hj
      by_cases hj' : j < e-b.s
      · obtain ⟨u,hu,hm,hp⟩ := prev j hj'
        exact ⟨u,by simp [lookup,hj',hu],List.mem_cons_of_mem _ hm,hp⟩
      have ho : j-(e-b.s) < b.s := by omega
      have hh := sum _ ho.le
      rw [Nat.add_sub_of_le (Nat.le_of_not_gt hj')] at hh
      exact ⟨⟨b,j-(e-b.s)⟩,by simp [lookup,hj',hj],List.mem_cons_self,place hv hk ho hh⟩

theorem Run.cell (hr : Run bound e later bs) (hw : Weights a e bs) (hi : i < e) :
    ∃ u, lookup e i bs = some u ∧ u.b ∈ bs ∧ Placed a i u :=
  (placed hr hw).2 i hi

theorem Run.weights {w : ℕ → ℤ} (hr : Run bound e later bs)
    (hw : weightsOK w e bs = true) (hc : ∀ i < e, a.b i = weight (w i)) :
    Weights a e bs := by
  induction hr with
  | initial => intro j hj; omega
  | @step e later b bs hv hk hs rest ih =>
    simp only [weightsOK,Bool.and_eq_true,List.all_eq_true,List.mem_range',
      decide_eq_true_eq] at hw
    intro j hj u hu
    by_cases hj' : j < e-b.s
    · exact ih hw.2 (fun k h => hc k (by omega)) j hj' u
        (by simpa [lookup,hj'] using hu)
    have hu' : (⟨b,j-(e-b.s)⟩ : Tick) = u := by simpa [lookup,hj',hj] using hu
    subst u
    rw [hc _ hj,hw.1 j ⟨j-(e-b.s),by omega,by omega⟩]
    rfl

theorem Run.first (hr : Run bound e later bs) (he : 0 < e) :
    ∃ b ∈ bs, lookup e 0 bs = some ⟨b,0⟩ ∧ b.l = 0 ∧
      (b.column b.n).top / 4000 ≤ (bound:ℝ)/10^9 := by
  induction hr with
  | initial => omega
  | @step e later b bs hv hk hs rest ih =>
    by_cases h : 0 < e-b.s
    · obtain ⟨p,hp,hl,hw,hb⟩ := ih h
      exact ⟨p,List.mem_cons_of_mem _ hp,by simp [lookup,h,hl],hw,hb⟩
    refine ⟨b,List.mem_cons_self,by simp [lookup,h,he],?_⟩
    have hz : e-b.s = 0 := by omega
    rw [hz] at rest
    cases rest with
    | initial hw hb => exact ⟨hw,hb⟩
    | step hv' _ hs' => exact absurd (hv'.length.trans hs') (by decide)

variable {α : Type} {f : Band → ℝ → α} {z : α} {u : Tick}

def endpoint (f : Band → ℝ → α) (z : α) : Option Band → α
  | none => z
  | some p => f p 1

def trace (f : Band → ℝ → α) (z : α) (later : Option Band) (e : ℕ)
    (bs : List Band) (i : ℕ) :=
  (lookup e i bs).elim (endpoint f z later) (fun u => f u.b u.t)

/-- Agreement of a supplied function at each transition, including the
terminal time. The two tables of amounts and factors may be paired. -/
def Aligned (f : Band → ℝ → α) (z : α) : Option Band → List Band → Prop
  | _, [] => True
  | p, b::bs => f b 0 = endpoint f z p ∧ Aligned f z (some b) bs

theorem Run.aligned (hr : Run bound e later bs)
    (hf : ∀ b ∈ bs, b.Valid → ∀ p, b.Linked p → (∀ d, p = some d → d.Valid) →
      f b 0 = endpoint f z p)
    (hp : ∀ d, later = some d → d.Valid) : Aligned f z later bs := by
  induction hr with
  | initial => trivial
  | step hv hk _ _ ih =>
    refine ⟨hf _ List.mem_cons_self hv _ hk hp,ih ?_ ?_⟩
    · exact fun b h => hf b (List.mem_cons_of_mem _ h)
    · rintro d hd
      cases hd
      exact hv

theorem trace_here (hu : lookup e i bs = some u) :
    trace f z later e bs i = f u.b u.t := by
  rw [trace,hu]
  rfl

theorem trace_end : trace f z later e bs e = endpoint f z later := by
  cases bs with
  | nil => rfl
  | cons b bs => simp [trace,lookup,show ¬e < e-b.s by omega]

theorem Tick.start (hv : b.Valid) : (Tick.mk b 0).t = 1 := by
  have hs : (0:ℝ) < b.s := by exact_mod_cast hv.length
  simp [Tick.t,hs.ne']

private theorem present (hr : Run bound e later bs) (hi : i < e) :
    lookup e i bs ≠ none := by
  induction hr with
  | initial => omega
  | @step e later b bs hv hk hs rest ih =>
    by_cases hj : i < e-b.s
    · simpa [lookup,hj] using ih hj
    · simp [lookup,hj,hi]

private theorem restrictTrace (hv : b.Valid) (hs : b.s ≤ e)
    (rest : Run bound (e-b.s) (some b) bs) (hi : i ≤ e-b.s) :
    trace f z later e (b::bs) i = trace f z (some b) (e-b.s) bs i := by
  rcases hi.eq_or_lt with rfl|hlt
  · have hh : e-b.s < e := by have := hv.length; omega
    rw [trace_end,endpoint,trace_here (u:=⟨b,0⟩) (by simp [lookup,hh]),Tick.start hv]
  · have hp : lookup e i (b::bs) = lookup (e-b.s) i bs := by simp [lookup,hlt]
    have hn := present rest hlt
    unfold trace
    rw [hp]
    cases he : lookup (e-b.s) i bs with
    | none => exact (hn he).elim
    | some => rfl

theorem Run.trace_next (hr : Run bound e later bs) (ha : Aligned f z later bs)
    (hi : i < e) (hu : lookup e i bs = some u) :
    trace f z later e bs (i+1) = f u.b u.next := by
  induction hr with
  | initial => omega
  | @step e later b bs hv hk hs rest ih =>
    rw [Aligned] at ha
    by_cases hj : i < e-b.s
    · rw [restrictTrace hv hs rest hj]
      exact ih ha.2 hj (by simpa [lookup,hj] using hu)
    have hu' : (⟨b,i-(e-b.s)⟩ : Tick) = u := by simpa [lookup,hj,hi] using hu
    subst u
    rcases (show i+1 ≤ e from hi).eq_or_lt with he|he
    · have h₀ : (i-(e-b.s):ℕ)+1 = b.s := by omega
      have h₁ : ((i-(e-b.s):ℕ):ℝ)+1 = b.s := by exact_mod_cast h₀
      rw [he,trace_end,← ha.1]
      simp [Tick.next,h₁]
    · have hu₁ : lookup e (i+1) (b::bs) = some ⟨b,i-(e-b.s)+1⟩ := by
        simp [lookup,he,show ¬i+1 < e-b.s by omega,
          show i+1-(e-b.s) = i-(e-b.s)+1 by omega]
      rw [trace_here hu₁]
      simp [Tick.t,Tick.next]

end Sharp.Windows.StripDP.NatControl
