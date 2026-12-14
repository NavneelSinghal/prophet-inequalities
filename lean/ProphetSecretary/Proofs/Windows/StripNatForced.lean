module

public import ProphetSecretary.Proofs.Windows.StripNatFinish
import all ProphetSecretary.Proofs.Windows.StripNatTime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A distinguished run can skip the blocks on which the only permitted
probability is one. The first stored block starts with the cumulative
weight of that prefix. The prefix charge is added once, at the end. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.NatControl
open Integer

inductive Suffix (k : ℕ) (first : Band) : ℕ → Option Band → List Band → Prop where
  | start : Suffix k first k (some first) []
  | step {e : ℕ} {later : Option Band} {b : Band} {bs : List Band}
      (hv : b.Valid) (hk : b.Linked later) (hs : b.s ≤ e)
      (rest : Suffix k first (e-b.s) (some b) bs) : Suffix k first e later (b::bs)

variable {k e i : ℕ} {later : Option Band} {bs : List Band} {b first : Band} {a : Test}

namespace Suffix

theorem advance (hb : b.ok = true) (hk : b.linkOK later = true) (hs : b.s ≤ e)
    (rest : Suffix k first (e-b.s) (some b) bs) : Suffix k first e later (b::bs) :=
  .step (Band.valid hb) (Band.linked hk) hs rest

theorem lower (hr : Suffix k first e later bs) : k ≤ e := by
  induction hr with
  | start => exact le_rfl
  | step _ _ _ _ ih => exact ih.trans (Nat.sub_le _ _)

theorem beginAt (hr : Suffix k first e later bs) :
    e = k ∧ later = some first ∨ lookup e k bs = some ⟨first,0⟩ := by
  induction hr with
  | start => exact Or.inl ⟨rfl,rfl⟩
  | @step e p b bs hv _ hs rest ih =>
    right
    have := hv.length
    rcases ih with ⟨he,hb⟩|hu
    · cases hb
      simp [lookup,he,show k < e by omega]
    · have h : k < e-b.s := by
        have hn : lookup (e-b.s) (e-b.s) bs = none := by
          cases bs with
          | nil => rfl
          | cons d ds => simp [lookup,show ¬e-b.s < e-b.s-d.s by omega]
        exact rest.lower.lt_of_ne (by intro h; rw [h,hn] at hu; contradiction)
      simp [lookup,h,hu]

private theorem placedFrom (hr : Suffix k first e later bs) (hw : Weights a e bs)
    (hbase : a.earlier k = weight first.l) :
    (∀ p, later = some p → a.earlier e = weight p.l) ∧
    ∀ j, k ≤ j → j < e → ∃ u, lookup e j bs = some u ∧ u.b ∈ bs ∧ Placed a j u := by
  induction hr with
  | start =>
    constructor
    · rintro p hp
      cases hp
      exact hbase
    · intro j hj ht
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
    · intro j hjk hj
      by_cases hj' : j < e-b.s
      · obtain ⟨u,hu,hm,hp⟩ := prev j hjk hj'
        exact ⟨u,by simp [lookup,hj',hu],List.mem_cons_of_mem _ hm,hp⟩
      have ho : j-(e-b.s) < b.s := by omega
      have hh := sum _ ho.le
      rw [Nat.add_sub_of_le (Nat.le_of_not_gt hj')] at hh
      exact ⟨⟨b,j-(e-b.s)⟩,by simp [lookup,hj',hj],List.mem_cons_self,place hv hk ho hh⟩

theorem cell (hr : Suffix k first e later bs) (hw : Weights a e bs)
    (hbase : a.earlier k = weight first.l) (hk : k ≤ i) (hi : i < e) :
    ∃ u, lookup e i bs = some u ∧ u.b ∈ bs ∧ Placed a i u :=
  (placedFrom hr hw hbase).2 i hk hi

theorem weights {w : ℕ → ℤ} (hr : Suffix k first e later bs)
    (hw : weightsOK w e bs = true) (hc : ∀ i < e, a.b i = weight (w i)) :
    Weights a e bs := by
  induction hr with
  | start => intro j hj u hu; simp [lookup] at hu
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

theorem layoutWeights {p : Strip.Input} (hr : Suffix k first 4000 none bs)
    (r : Strip.Row) {layout : List (ℕ × ℕ)} (hl : bs.map Band.segment = layout)
    (hw : layoutOK p.omega 4000 layout = true) : Weights (p.full r) 4000 bs :=
  hr.weights (w:=p.omega) (by rw [weights_layout,hl,hw]) (fun _ hi => input_b p r hi)

variable {α : Type} {f : Band → ℝ → α} {z : α} {u : Tick}

private theorem available (hr : Suffix k first e later bs) (hki : k ≤ i) (hi : i < e) :
    lookup e i bs ≠ none := by
  induction hr with
  | start => omega
  | @step e later b bs hv hk hs rest ih =>
    by_cases hj : i < e-b.s
    · simpa [lookup,hj] using ih hj
    · simp [lookup,hj,hi]

private theorem restrictSuffix (hv : b.Valid) (hs : b.s ≤ e)
    (rest : Suffix k first (e-b.s) (some b) bs) (hki : k ≤ i) (hi : i ≤ e-b.s) :
    trace f z later e (b::bs) i = trace f z (some b) (e-b.s) bs i := by
  rcases hi.eq_or_lt with rfl|hlt
  · have hh : e-b.s < e := by have := hv.length; omega
    rw [trace_end,endpoint,trace_here (u:=⟨b,0⟩) (by simp [lookup,hh]),Tick.start hv]
  · have hp : lookup e i (b::bs) = lookup (e-b.s) i bs := by simp [lookup,hlt]
    have hn := available rest hki hlt
    unfold trace
    rw [hp]
    cases he : lookup (e-b.s) i bs with
    | none => exact (hn he).elim
    | some => rfl

theorem trace_next (hr : Suffix k first e later bs) (ha : Aligned f z later bs)
    (hki : k ≤ i) (hi : i < e) (hu : lookup e i bs = some u) :
    trace f z later e bs (i+1) = f u.b u.next := by
  induction hr with
  | start => omega
  | @step e later b bs hv hk hs rest ih =>
    rw [Aligned] at ha
    by_cases hj : i < e-b.s
    · rw [restrictSuffix hv hs rest (hki.trans (Nat.le_succ i)) hj]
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

theorem grids (hr : Suffix k first e later bs) (hc : ∀ b ∈ bs, b.gridOK b.n = true)
    (hn : a.n = 1000) (j : ℕ) (hp : ∀ p, later = some p → p.Grid p.n) :
    Aligned (Band.values (a.u j)) (0,0) later bs := by
  induction hr with
  | start => trivial
  | @step e p b bs hv hk _ _ ih =>
    have g := Band.grid_of_ok le_rfl (hc _ List.mem_cons_self)
    refine ⟨?_,ih (fun z hz => hc z (List.mem_cons_of_mem _ hz)) ?_⟩
    · cases p with
      | none => exact Band.terminal hn hk hv g j
      | some p => exact Band.agree hn hk hv g (hp p rfl) j
    · rintro d hd
      cases hd
      exact g

theorem valid (hr : Suffix k first e later bs) : ∀ b ∈ bs, b.Valid := by
  induction hr with
  | start => simp
  | step hv _ _ _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hm
    · exact hv
    · exact ih d hm


/-- For the distinguished window, the first non-forced block still has
cap one. We allow a lower cap as well by including the affine correction. -/
def initialOK (b : Band) (cost bound : ℤ) :=
  let c := (b.entry b.n).read
  decide (c.top - (2000-(b.knot b.n:ℤ))*b.l*c.f + cost ≤ bound*4000*2000*2^43)

private theorem fullValue (g : b.Grid b.n) (v : b.Valid) :
    (Band.values 1 b 1).1 = (b.column b.n).top -
      (1-b.pos b.n)*weight b.l*(b.column b.n).f := by
  have h : b.pos b.n ≤ 1 := by
    have hh : (b.knot b.n:ℝ) ≤ 2000 := by exact_mod_cast (v.order _ v.nonempty le_rfl).2.1
    simp only [Band.pos,Integer.prob,Int.cast_natCast]
    linarith
  rw [Band.values]
  split
  next hw =>
    have he := le_antisymm hw h
    rw [show b.read 1 b.n = b.column b.n by rw [he,Band.read_end g v]]
    simp [Column.amount,line,← he]
  next => simp [Column.amount,Column.factor,line]

variable {cost bound : ℤ} {D : Bool}

theorem initial (g : b.Grid b.n) (v : b.Valid) (hc : initialOK b cost bound = true) :
    ((Band.values 1 b 1).1 + price cost) / 4000 ≤ (bound : ℝ)/10^9 := by
  unfold initialOK at hc
  have h := (Int.cast_le (R:=ℝ)).mpr (of_decide_eq_true hc)
  push_cast at h
  rw [fullValue g v]
  simp only [Band.column,Col.read,price,Band.pos,Integer.prob,weight,factor,Int.cast_natCast]
  linarith only [h]

theorem controls (hm : a.m = 4000) (hn : a.n = 1000)
    (hr : Suffix k first a.m none bs) (hw : Weights a a.m bs)
    (hg : ∀ b ∈ bs, b.gridOK b.n = true) (hc : Prices a D bs)
    (hbase : a.earlier k = weight first.l)
    (hf : ∀ i < k, ∀ j, a.permit D i j → j = a.n)
    (hp : accumulated a D k ≤ price cost) (hi : initialOK first cost bound = true) :
    Strip.Controls a D ((bound : ℝ)/10^9) := by
  let V := fun i j => trace (Band.values (a.u j)) (0,0) none a.m bs i
  let A : Table := fun i j => (V i j).1
  let F : Table := fun i j => (V i j).2
  have here {i : ℕ} {u : Tick} (hu : lookup a.m i bs = some u) (j : ℕ) :
      (A i j,F i j) = Band.values (a.u j) u.b u.t := trace_here hu
  have grid (b) (h : b ∈ bs) := Band.grid_of_ok le_rfl (hg b h)
  refine ⟨k,A,F,hr.lower,hf,?_,?_,?_,?_,?_⟩
  · intro j _
    have ht : V a.m j = (0,0) := trace_end
    simp [A,F,ht]
  · intro i hi
    rcases (Finset.mem_Icc.mp hi).2.eq_or_lt with rfl|hlt
    · have ht : V a.m 0 = (0,0) := trace_end
      simp [A,F,ht]
    obtain ⟨u,hu,hb,hp⟩ := hr.cell hw hbase (Finset.mem_Icc.mp hi).1 hlt
    have hz := here hu 0
    rw [show a.u 0 = 0 by simp [Test.u], Band.at_zero (grid _ hb) hp.valid] at hz
    exact Prod.mk.inj hz
  · intro i hi j hj hp
    have ht := (Finset.mem_Ico.mp hi).2
    obtain ⟨u,hu,hb,hv⟩ := hr.cell hw hbase (Finset.mem_Ico.mp hi).1 ht
    obtain ⟨hwj,hcharge,hdebit⟩ := hc i ht u hu j hj hp
    have h₀ := here hu j
    have h₁ : (A (i+1) j,F (i+1) j) = Band.values (a.u j) u.b u.next :=
      hr.trace_next (hr.grids hg hn j (by simp)) (Finset.mem_Ico.mp hi).1 ht hu
    rw [Band.values,ite_eq_left hwj] at h₀ h₁
    exact ⟨_,_,_,_,_,_,_,⟨hv.pos,hv.bounds,hcharge,hdebit,(Prod.mk.inj h₀).1,(Prod.mk.inj h₁).1,
      (Prod.mk.inj h₀).2,(Prod.mk.inj h₁).2⟩,
      Band.checked (grid _ hb) hv.valid hn hj hwj⟩
  · intro i hi j _
    obtain ⟨u,hu,hb,hv⟩ := hr.cell hw hbase (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
    exact Band.across (grid _ hb) hv.valid hn hv.unit hv.single hv.earlier (here hu)
  · have hu := hr.beginAt.resolve_left (by simp)
    have hkt : k < a.m := by
      apply hr.lower.lt_of_ne
      intro hk
      rw [hk] at hu
      cases bs with
      | nil => contradiction
      | cons d ds => simp [lookup,show ¬a.m < a.m-d.s by omega] at hu
    obtain ⟨u,h,hb,hv⟩ := hr.cell hw hbase le_rfl hkt
    rw [hu] at h
    cases h
    have eq := here hu a.n
    rw [show a.u a.n = 1 by norm_num [Test.u,hn], Tick.start hv.valid] at eq
    have ha := congrArg Prod.fst eq
    change A k a.n = (Band.values 1 first 1).1 at ha
    rw [ha,hm]
    exact le_trans (div_le_div_of_nonneg_right (add_le_add le_rfl hp) (by norm_num))
      (initial (grid _ hb) hv.valid hi)

end Suffix

/-- Use the ordinary block starting at the same time to recover the
sum of all weights before the distinguished run starts. -/
theorem Run.weightAt {bound : ℤ} (hr : Run bound e later bs) (hw : Weights a e bs)
    (hk : k < e) (hu : lookup e k bs = some ⟨b,0⟩) (hl : b.l = first.l) :
    a.earlier k = weight first.l := by
  obtain ⟨u,h,_,hv⟩ := hr.cell hw hk
  rw [hu] at h
  cases h
  have ht := hv.earlier
  rw [Tick.start hv.valid] at ht
  simpa [line,hl] using ht

/-- Lists are ordered backwards, so removal of forced time cells
amounts to taking a list prefix. -/
theorem layoutPrefix {w : ℕ → ℤ} {xs ys : List (ℕ × ℕ)}
    (h : layoutOK w e (xs ++ ys) = true) : layoutOK w e xs = true := by
  induction xs generalizing e with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s,v⟩
    rw [List.cons_append,layoutOK,Bool.and_eq_true] at h
    rw [layoutOK,h.1,ih h.2]
    rfl

end Sharp.Windows.StripDP.NatControl
