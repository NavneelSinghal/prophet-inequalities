module

public import ProphetSecretary.Proofs.IID.MiddleSegment

/-! Composition of certified time steps. At a shared endpoint the solutions
have the same state and hence the same velocity. The two derivatives within
the adjoining closed intervals form a derivative on their union, including
when one of the intervals consists of a single point. -/

@[expose] public section
open Real Set
open scoped Topology
namespace Sharp.IID.Middle.Model

variable {n : ℕ} {a b c : Point n} {F : Field n} {W U : Box n}

private theorem solves_join {u v w : ℝ} {x : ℝ → Vec n} (hu : u ≤ v) (hw : v ≤ w)
    (hl : Solves F (Icc u v) x) (hr : Solves F (Icc v w) x) :
    Solves F (Icc u w) x := by
  intro t ht
  rcases lt_trichotomy t v with h|rfl|h
  · apply (hl t ⟨ht.1,h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)]
      with s hs hst
    exact ⟨hs.1,hst.le⟩
  · rw [← Icc_union_Icc_eq_Icc hu hw]
    exact (hl _ (right_mem_Icc.mpr hu)).union (hr _ (left_mem_Icc.mpr hw))
  · apply (hr t ⟨h.le,ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)]
      with s hs hst
    exact ⟨hst.le,hs.2⟩

theorem Segment.trans (h₁ : Segment F W a b) (h₂ : Segment F W b c) :
    Segment F W a c := by
  refine ⟨h₁.1.trans h₂.1, ?_⟩
  intro y hy
  obtain ⟨x,hx,dx,wx,xb⟩ := h₁.2 y hy
  obtain ⟨z,hz,dz,wz,zc⟩ := h₂.2 _ xb
  let f := fun t => if t ≤ Q.val b.t then x t else z t
  have he (t : ℝ) (ht : t ≤ Q.val b.t) : f t = x t := ite_eq_left ht
  have he' (t : ℝ) (ht : Q.val b.t ≤ t) : f t = z t := by
    rcases ht.eq_or_lt with rfl|hlt
    · exact (he _ le_rfl).trans hz.symm
    · exact ite_eq_right hlt.not_ge
  refine ⟨f, (he _ h₁.1).trans hx, solves_join h₁.1 h₂.1 ?_ ?_, ?_, ?_⟩
  · intro t ht
    rw [he t ht.2]
    exact (dx t ht).congr_of_mem (fun s hs => he s hs.2) ht
  · intro t ht
    rw [he' t ht.1]
    exact (dz t ht).congr_of_mem (fun s hs => he' s hs.1) ht
  · intro t ht
    rcases le_total t (Q.val b.t) with hl|hr
    · rw [he t hl]
      exact wx t ⟨ht.1,hl⟩
    · rw [he' t hr]
      exact wz t ⟨hr,ht.2⟩
  · rw [he' _ h₂.1]
    exact zc

def boxSubset (X Y : Box n) : Bool :=
  (List.finRange n).all fun i => (X i).subset (Y i)

theorem Mem.of_subset {x : Vec n} (h : Mem U x) (hsub : boxSubset U W = true) : Mem W x :=
  fun i => (h i).subset (List.all_eq_true.mp hsub i (List.mem_finRange i))

theorem Segment.weaken (h : Segment F U a b) (hsub : boxSubset U W = true) :
    Segment F W a b := by
  refine ⟨h.1, ?_⟩
  intro y hy
  obtain ⟨x,hx,dx,wx,xb⟩ := h.2 y hy
  exact ⟨x,hx,dx,fun _ ht => (wx _ ht).of_subset hsub,xb⟩

theorem Segment.finish (h : Segment F W a b) (ht : b.t = c.t)
    (hsub : boxSubset b.box c.box = true) : Segment F W a c := by
  unfold Segment
  rw [← ht]
  refine ⟨h.1, ?_⟩
  intro y hy
  obtain ⟨x,hx,dx,wx,xb⟩ := h.2 y hy
  exact ⟨x,hx,dx,wx,xb.of_subset hsub⟩

/-- Each step starts at the preceding endpoint. At the final time only
containment in the requested terminal box is required. Empty lists fail. -/
def chain (F : Field n) (W : Box n) (b : Point n) : Point n → List (Step n) → Bool
  | _, [] => false
  | a, s :: ss => s.test a F && boxSubset s.whole W &&
      (if ss.isEmpty then decide (s.next.t = b.t) && boxSubset s.next.box b.box
       else chain F W b s.next ss)

theorem chain_sound {s : List (Step n)} (h : chain F W b a s = true) :
    Segment F W a b := by
  induction s generalizing a with
  | nil => simp [chain] at h
  | cons s ss ih =>
    rw [chain, Bool.and_eq_true, Bool.and_eq_true] at h
    have hs := (Step.sound h.1.1).weaken h.1.2
    have ht := h.2
    split at ht
    · rw [Bool.and_eq_true, decide_eq_true_eq] at ht
      exact hs.finish ht.1 ht.2
    · exact hs.trans (ih ht)

end Sharp.IID.Middle.Model
