module

public import ProphetSecretary.Proofs.FO.LargeScale
public import ProphetSecretary.Proofs.FO.DistinguishedRectangle

/-!
The strip cover in free-order/supplement/large.py, check_cover.
The records in boxes.txt are already grouped by horizontal interval.
Within each group the vertical intervals run from top to bottom, so
the checker can descend through them in that order.
-/

@[expose] public section

namespace Sharp.FO.Large
open Set Big

structure Rect where
  d₀ : ℕ
  d₁ : ℕ
  v₀ : ℕ
  v₁ : ℕ

def Rect.Valid (r : Rect) : Prop :=
  ∃ b : Box, b.Valid ∧ b.d₀ = (r.d₀:ℝ)/scale ∧ b.d₁ = (r.d₁:ℝ)/scale ∧
    b.v₀ = (r.v₀:ℝ)/scale ∧ b.v₁ = (r.v₁:ℝ)/scale

namespace Cover

/-- At the bottom of a strip, max(0, .01 - hi²) is a lower bound. -/
def bottom (hi v : ℕ) : Bool :=
  decide (v = 0 ∨ 100*(v*scale + hi^2) ≤ scale^2)

/-- At the top, min(1/4, hi - lo², (1 - lo)²) is an upper bound. -/
def top (lo hi v : ℕ) : Bool :=
  decide (scale ≤ 4*v ∨ hi*scale ≤ v*scale + lo^2 ∨ (scale-lo)^2 ≤ v*scale)

/-- Each rectangle spans the strip and reaches the preceding lower endpoint. -/
def vertical (lo hi : ℕ) : ℕ → List Rect → Bool
  | _, [] => false
  | y, r :: rs => decide (r.d₀ ≤ lo ∧ hi ≤ r.d₁ ∧ y ≤ r.v₁) &&
      (bottom hi r.v₀ || vertical lo hi r.v₀ rs)

def horizontal : ℕ → List (List Rect) → Bool
  | _, [] => false
  | _, [] :: _ => false
  | lo, (r :: rs) :: xs =>
    top lo r.d₁ r.v₁ && vertical lo r.d₁ r.v₁ (r :: rs) &&
      (decide (802*scale ≤ 1000*r.d₁) || horizontal r.d₁ xs)

def check (xs : List (List Rect)) := horizontal (scale/100) xs

private lemma hs : 0 < (scale:ℝ) := by norm_num [scale]

variable {lo hi y : ℕ} {d v : ℝ}

private lemma bottom_sound (h : bottom hi y = true)
    (hr : Region d v) (hd : d ≤ (hi:ℝ)/scale) : (y:ℝ)/scale ≤ v := by
  rcases of_decide_eq_true h with e|e
  · rw [e,Nat.cast_zero,zero_div]; exact (le_max_left ..).trans hr.2.1
  have he : (100:ℝ)*(y*scale+(hi:ℝ)^2) ≤ (scale:ℝ)^2 := by exact_mod_cast e
  have h0 : 0 ≤ d := by linarith only [hr.1.1]
  calc
    _ ≤ 0.01 - ((hi:ℝ)/scale)^2 := by
      have := hs
      field_simp
      linarith only [he]
    _ ≤ 0.01 - d^2 := sub_le_sub_left (pow_le_pow_left₀ h0 hd 2) _
    _ ≤ v := (le_max_right ..).trans hr.2.1

private lemma top_sound (h : top lo hi y = true) (hr : Region d v)
    (hl : (lo:ℝ)/scale ≤ d) (hu : d ≤ (hi:ℝ)/scale) : v ≤ (y:ℝ)/scale := by
  have hS := hs
  have hlo : 0 ≤ (lo:ℝ)/scale := div_nonneg (Nat.cast_nonneg _) hs.le
  obtain ⟨hb,hv⟩ := le_min_iff.mp hr.2.2
  obtain ⟨hv,hw⟩ := le_min_iff.mp hv
  rcases of_decide_eq_true h with e|e|e
  · have he : (scale:ℝ) ≤ 4*y := by exact_mod_cast e
    apply hb.trans
    field_simp
    linarith only [he]
  · have he : (hi:ℝ)*scale ≤ y*scale+(lo:ℝ)^2 := by exact_mod_cast e
    refine hv.trans ((sub_le_sub hu (pow_le_pow_left₀ hlo hl 2)).trans ?_)
    field_simp
    linarith only [he]
  · have hd : d ≤ 1 := by linarith only [hr.1.2]
    have hn : lo ≤ scale := Nat.cast_le (α := ℝ) |>.mp ((div_le_one hs).mp (hl.trans hd))
    have he := Nat.cast_le (α := ℝ) |>.mpr e
    rw [Nat.cast_pow,Nat.cast_sub hn,Nat.cast_mul] at he
    refine hw.trans ((pow_le_pow_left₀ (sub_nonneg.mpr hd) (sub_le_sub_left hl 1) 2).trans ?_)
    field_simp
    linarith only [he]

private lemma vertical_sound {rs : List Rect} (h : vertical lo hi y rs = true)
    (hr : Region d v) (hl : (lo:ℝ)/scale ≤ d) (hu : d ≤ (hi:ℝ)/scale) (hy : v ≤ (y:ℝ)/scale) :
    ∃ r ∈ rs, d ∈ Icc ((r.d₀:ℝ)/scale) ((r.d₁:ℝ)/scale) ∧
      v ∈ Icc ((r.v₀:ℝ)/scale) ((r.v₁:ℝ)/scale) := by
  induction rs generalizing y with
  | nil => simp [vertical] at h
  | cons r rs ih =>
    rw [vertical,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    obtain ⟨⟨ha,hb,hc⟩,ht⟩ := h
    by_cases h0 : (r.v₀:ℝ)/scale ≤ v
    · exact ⟨r,List.mem_cons_self,⟨(div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) hs.le).trans hl,
        hu.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) hs.le)⟩,
        h0,hy.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) hs.le)⟩
    · have htail := ht.resolve_left (fun e => h0 (bottom_sound e hr hu))
      obtain ⟨s,hmem,h1,h2⟩ := ih htail (le_of_not_ge h0)
      exact ⟨s,List.mem_cons_of_mem _ hmem,h1,h2⟩

private lemma horizontal_sound {xs : List (List Rect)}
    (h : horizontal lo xs = true) (hr : Region d v) (hl : (lo:ℝ)/scale ≤ d)
    (valid : ∀ l ∈ xs, ∀ r ∈ l, r.Valid) : ∃ b : Box, b.Valid ∧ b.covers d v := by
  induction xs generalizing lo with
  | nil => simp [horizontal] at h
  | cons l xs ih =>
    cases l with
    | nil => simp [horizontal] at h
    | cons r rs =>
      rw [horizontal,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨ht,hv⟩,he⟩ := h
      by_cases hu : d ≤ (r.d₁:ℝ)/scale
      · obtain ⟨a,ha,hd,hw⟩ := vertical_sound hv hr hl hu (top_sound ht hr hl hu)
        obtain ⟨b,hb,h0,h1,h2,h3⟩ := valid _ List.mem_cons_self _ ha
        exact ⟨b,hb,by rw [Box.covers,h0,h1,h2,h3]; exact ⟨hd,hw⟩⟩
      · have ht' : horizontal r.d₁ xs = true := by
          refine he.resolve_left (fun h => hu (hr.1.2.trans ?_))
          have he' : (802:ℝ)*scale ≤ 1000*r.d₁ := by exact_mod_cast h
          rw [le_div_iff₀ hs]
          linarith only [he']
        exact ih ht' (le_of_not_ge hu) (fun l h => valid l (List.mem_cons_of_mem _ h))

theorem sound (xs : List (List Rect)) (h : check xs = true)
    (valid : ∀ l ∈ xs, ∀ r ∈ l, r.Valid) (d v : ℝ) (hr : Region d v) :
    ∃ b : Box, b.Valid ∧ b.covers d v := by
  refine horizontal_sound h hr (le_trans ?_ hr.1.1) valid
  norm_num [scale]

end Cover
end Sharp.FO.Large
