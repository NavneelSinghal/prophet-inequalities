module

public import ProphetSecretary.Proofs.Finite.Clocks

/-! Conditional on the ordered clock times, an arbitrary legal rule is a
finite prefix rule. Unseen labels can be put at the current time, as the
policy sees only the strict past and the one offer being evaluated. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical ENNReal Sharp.Cloud

namespace Sharp.PS.Clocks

open Sharp.PS.Finite

variable {n k : ℕ} {a : Fin n ↪ ℕ} {X : Family n} {G : Game} {B : ℝ} {r : Policy}

abbrev Prefix (n k : ℕ) := (Fin k → Observation n) × Observation n × ℝ
abbrev Pattern (n k : ℕ) := (Fin k → Fin n) × Fin n
abbrev Data (k : ℕ) := (Fin k → ℝ) × ℝ × ℝ

def unpack (z : Prefix n k) : Pattern n k × Data k :=
  (((fun j => (z.1 j).1),z.2.1.1),(fun j => (z.1 j).2),z.2.1.2,z.2.2)

theorem unpack_meas : Measurable (unpack (n := n) (k := k)) := by
  unfold unpack
  fun_prop

def assignPrefix (t : Fin n → ℝ) (i : Fin n) (p : Pattern n i.val) (j : Fin n) : ℝ :=
  if j = p.2 then t i else if h : ∃ l, p.1 l = j then t (h.choose.castLT
    (h.choose.isLt.trans i.isLt)) else t i

def extend (p : Pattern n k) (v : Data k) (j : Fin n) : ℝ :=
  if j = p.2 then v.2.1 else if h : ∃ l, p.1 l = j then v.1 h.choose else 0

def checkPrefix (G : Game) (r : Policy) (a : Fin n ↪ ℕ) (t : Fin n → ℝ) (i : Fin n)
    (z : Pattern n i.val × Data i.val) : Prop :=
  let ω := encode a (assignPrefix t i z.1) (extend z.1 z.2)
  Game.readEvent ω (.inl (a z.1.2)) ∈ G.candidates r (z.2.2.2,ω)

theorem measurable_checkPrefix (hl : G.Legal r) (a : Fin n ↪ ℕ) (t : Fin n → ℝ) (i : Fin n) :
    MeasurableSet {z | checkPrefix G r a t i z} := by
  rw [measurableSet_setOfPred]
  apply measurable_from_prod_countable_right
  intro p
  have he : Measurable (extend p) := by
    refine Measurable.of_eval fun j => ?_
    unfold extend
    split_ifs <;> fun_prop
  have hω := (measurable_encode a).comp
    ((measurable_const (a := assignPrefix t i p)).prodMk he)
  have he' := hl.2.1 _ (Game.measurable_readEvent (.inl (a p.2)))
  exact measurableSet_setOfPred.mp ((measurable_snd.snd.prodMk hω) he')

def prefixRule (hl : G.Legal r) (a : Fin n ↪ ℕ) (t : Fin n → ℝ) : Rule n where
  take k z := if h : k < n then
    if checkPrefix G r a t ⟨k,h⟩ (unpack z) then true else false else false
  measurable k := by
    by_cases h : k < n
    · simp only [dite_eq_left h]
      exact Measurable.ite (unpack_meas (measurable_checkPrefix hl a t ⟨k,h⟩))
        measurable_const measurable_const
    · simp [h]

def offerAt (a : Fin n ↪ ℕ) (t x : Fin n → ℝ) (σ : Order n) (i : Fin n) : Event :=
  (t i, a (σ i) + 1, x (σ i))

theorem mem_points (a : Fin n ↪ ℕ) (t x : Fin n → ℝ) (σ : Order n) (i : Fin n) :
    offerAt a t x σ i ∈ points a (assign t σ) x :=
  ⟨σ i,by simp [offerAt,assign]⟩

theorem points_eq (a : Fin n ↪ ℕ) (t x : Fin n → ℝ) (σ : Order n) :
    points a (assign t σ) x = range (offerAt a t x σ) := by
  refine Set.Subset.antisymm ?_ (range_subset_iff.mpr (mem_points a t x σ))
  rintro _ ⟨j,rfl⟩
  exact ⟨σ.symm j,by simp [offerAt,assign]⟩

def past (σ : Order n) (i : Fin n) : Pattern n i.val :=
  (fun j => σ (j.castLT (j.isLt.trans i.isLt)),σ i)

def observed (x : Fin n → ℝ) (σ : Order n) (i : Fin n) (u : ℝ) : Data i.val :=
  (fun j => x (σ (j.castLT (j.isLt.trans i.isLt))),x (σ i),u)

theorem prefix_at (t x : Fin n → ℝ) (σ : Order n) (i j : Fin n) (u : ℝ) :
    assignPrefix t i (past σ i) (σ j) = (if j < i then t j else t i) ∧
    (j ≤ i → extend (past σ i) (observed x σ i u) (σ j) = x (σ j)) := by
  unfold assignPrefix extend
  by_cases hj : j = i
  · subst j
    simp [past,observed]
  have hne : σ j ≠ (past σ i).2 := σ.injective.ne hj
  rw [ite_eq_right hne,ite_eq_right hne]
  by_cases hex : ∃ l, (past σ i).1 l = σ j
  · have hh : hex.choose.castLT (hex.choose.isLt.trans i.isLt) = j :=
      σ.injective hex.choose_spec
    have hji : j < i := hh ▸ hex.choose.isLt
    rw [dite_eq_left hex,dite_eq_left hex,ite_eq_left hji]
    unfold observed
    simp only [hh,implies_true,and_self]
  · have nh : ¬ j < i := fun hji => hex ⟨⟨j.val,hji⟩,rfl⟩
    rw [dite_eq_right hex,dite_eq_right hex,ite_eq_right nh]
    exact ⟨rfl,fun hji => (nh (lt_of_le_of_ne hji hj)).elim⟩


theorem prefix_take_iff (hr : Realizes G X a) (hl : G.Legal r) {t : Fin n → ℝ}
    (ht : StrictMono t) (σ : Order n) (i : Fin n) (x : Fin n → ℝ) (u : ℝ) :
    take (prefixRule hl a t) σ i (x,u) ↔
      offerAt a t x σ i ∈ eligible r u (points a (assign t σ) x) := by
  let p := past σ i
  let v := observed x σ i u
  let s := assignPrefix t i p
  let y := extend p v
  have he (j : Fin n) : s (σ j) = (if j < i then t j else t i) ∧
      (j ≤ i → y (σ j) = x (σ j)) := prefix_at t x σ i j u
  have heq : Game.readEvent (encode a s y) (.inl (a (σ i))) = offerAt a t x σ i := by
    simp [Game.readEvent,encode_at,(he i).1,(he i).2 le_rfl,offerAt]
  have hi : offerAt a t x σ i ∈ points a s y :=
    ⟨σ i,by simp [offerAt,(he i).1,(he i).2 le_rfl]⟩
  have hhist : {b ∈ points a s y | b.1 < t i} =
      {b ∈ points a (assign t σ) x | b.1 < t i} := by
    rw [points_eq]
    ext e
    constructor
    · rintro ⟨⟨j,rfl⟩,hj⟩
      obtain ⟨j,rfl⟩ := σ.surjective j
      change s (σ j) < t i at hj
      have hji : j < i := by
        by_contra hn
        rw [(he j).1,ite_eq_right hn] at hj
        exact lt_irrefl _ hj
      exact ⟨⟨j,by simp [offerAt,(he j).1,hji,(he j).2 hji.le]⟩,hj⟩
    · rintro ⟨⟨j,rfl⟩,hj⟩
      have hji : j < i := ht.lt_iff_lt.mp hj
      exact ⟨⟨σ j,by simp [offerAt,(he j).1,hji,(he j).2 hji.le]⟩,hj⟩
  unfold take prefixRule
  simp [i.isLt]
  change Game.readEvent (encode a s y) (.inl (a (σ i))) ∈
    eligible r u (G.events (encode a s y)) ↔ _
  rw [encode_events hr,heq]
  simp only [eligible,mem_ofPred_eq,hi,mem_points,true_and]
  change r u {b ∈ points a s y | b.1 < t i} _ ↔ _
  rw [hhist]
  rfl

theorem reward_eq {t : Fin n → ℝ} (ht : StrictMono t) (σ : Order n) (x : Fin n → ℝ)
    (u : ℝ) (r' : Rule n)
    (he : ∀ i, take r' σ i (x,u) ↔ offerAt a t x σ i ∈ eligible r u (points a (assign t σ) x)) :
    reward r' σ x u = amount (first (eligible r u (points a (assign t σ) x))) := by
  let S := Finset.univ.filter fun i => take r' σ i (x,u)
  let A := eligible r u (points a (assign t σ) x)
  have he' (i : Fin n) : i ∈ S ↔ offerAt a t x σ i ∈ A :=
    (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).trans (he i)
  have hex (e : Event) (he : e ∈ A) : ∃ j ∈ S, offerAt a t x σ j = e := by
    have hm := he.1
    rw [points_eq] at hm
    obtain ⟨i,rfl⟩ := hm
    exact ⟨i,(he' i).mpr he,rfl⟩
  change (if h : S.Nonempty then x (σ (S.min' h)) else 0) = amount (first A)
  split_ifs with h
  · let i := S.min' h
    have hi : i ∈ S := S.min'_mem h
    have hf : firstIn A (offerAt a t x σ i) := by
      refine ⟨(he' i).mp hi,fun e he => ?_⟩
      obtain ⟨j,hj,rfl⟩ := hex e he
      exact ht.monotone (S.min'_le j hj)
    have hu : ∃! e, firstIn A e := by
      refine ⟨_,hf,fun e he => ?_⟩
      obtain ⟨j,hj,rfl⟩ := hex e he.1
      have heq : j = i := ht.injective (le_antisymm (he.2 _ hf.1) (hf.2 _ he.1))
      rw [heq]
    rw [first,dite_eq_left hu,hu.unique hu.exists.choose_spec hf]
    rfl
  · have hn : ¬∃! e, firstIn A e := by
      rintro ⟨e,he,_⟩
      obtain ⟨j,hj,_⟩ := hex e he.1
      exact h ⟨j,hj⟩
    rw [first,dite_eq_right hn]
    rfl


end Sharp.PS.Clocks
