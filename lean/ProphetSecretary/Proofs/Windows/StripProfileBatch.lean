module

public import ProphetSecretary.Proofs.Windows.StripInputTest

/-! The two fine envelope checks can be replayed in disjoint batches.
The starting polygon is shared by all profiles at a given reward. -/
@[expose] public section
open Real Set
namespace Sharp.Windows.Strip
open StripChord Exact

def spanOK (f : ℕ → Bool) (a b : ℕ) :=
  (List.range' a (b-a)).all f

def Span (f : ℕ → Bool) (a b : ℕ) := ∀ i, a ≤ i → i < b → f i = true

theorem Span.prove {f : ℕ → Bool} {a b : ℕ} (h : spanOK f a b = true) : Span f a b := by
  intro i hl hu
  simp only [spanOK,List.all_eq_true,List.mem_range'] at h
  exact h i ⟨i-a,by omega,by omega⟩

theorem Span.join {f : ℕ → Bool} {a b c : ℕ} (h : Span f a b) (k : Span f b c) :
    Span f a c := by
  intro i hl hu
  rcases Nat.lt_or_ge i b with hi|hi
  · exact h i hl hi
  · exact k i hi hu

theorem Span.all {f : ℕ → Bool} {b : ℕ} (h : Span f 0 b) : (List.range b).all f = true :=
  List.all_eq_true.mpr (fun i hi => h i (Nat.zero_le i) (List.mem_range.mp hi))

def Tables.fineItem (d : Tables) (i : ℕ) :=
  let j := min (i/40) 99
  let k := (i:ℤ)-40*j
  decide ((40-k)*d.upper j + k*d.upper (j+1) ≤ 40*d.U i)

def Tables.sweepItem (d : Tables) (i : ℕ) :=
  (d.reasons (i+1)).check d.lower d.upper d.cum d.L d.early (i+1)

def Tables.header (d : Tables) (g : ℚ) (v : Vertices) (cs : List Split) :=
  coarseOK g v cs d.lower d.upper d.ends && decide ((d.L 4000:ℚ)/S ≤ g) &&
  prepOK d.upper d.cum

theorem Tables.of_batches {d : Tables} {g : ℚ} {v : Vertices} {cs : List Split}
    (h : d.header g v cs = true) (hf : Span d.fineItem 0 4001)
    (hs : Span d.sweepItem 0 4000) : d.check g v cs = true := by
  simp only [header,Bool.and_eq_true] at h
  simp only [check,sweepOK,Bool.and_eq_true]
  exact ⟨⟨⟨h.1.1,hf.all⟩,h.1.2⟩,h.2,hs.all⟩

def packed (bits : ℕ) (chunks : Array ℕ) (i : ℕ) : ℕ :=
  (chunks[i/64]?.getD 0 >>> (i%64*bits)) % (2^bits)

def decodeWitness (w : ℕ) : Witness :=
  if w = 0 then .inherited
  else if w < 32768 then .clash (w/128%128) (w%128)
  else .area (w/128%128) (w%128)

end Sharp.Windows.Strip
