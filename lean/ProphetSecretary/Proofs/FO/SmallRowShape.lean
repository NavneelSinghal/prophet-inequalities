module

public import ProphetSecretary.Proofs.FO.SmallConcave

/-! Discrete upper bounds for the row maxima in small.py:aggregate.
Each branch has a concave prefix and a convex suffix after multiplying
by the positive column index. A witness, its two neighbors and the far
endpoint suffice for the upper test. -/

@[expose] public section
namespace Sharp.FO.Small.Row

variable {f : ℕ → ℤ} {l r i j k w : ℕ}

lemma decreasing (hf : Conc f l r) (hli : l ≤ i) (hij : i < j) (hjr : j ≤ r)
    (hi : f (i+1) ≤ f i) : f j ≤ f (i+1) := by
  suffices f j ≤ f (i+1) ∧ f j ≤ f (j-1) from this.1
  induction j, hij using Nat.le_induction with
  | base => exact ⟨le_rfl,hi⟩
  | succ a hia ih =>
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    have h := hf (a-1) (by omega) (by omega)
    rw [show a-1+2 = a+1 by omega, show a-1+1 = a by omega] at h
    rw [Nat.add_sub_cancel]
    omega

lemma increasing (hf : Conc f l r) (hli : l ≤ i) (hij : i < j) (hjr : j ≤ r)
    (hj : f (j-1) ≤ f j) : f i ≤ f (j-1) := by
  have hh : (1:ℤ) ≤ (j:ℤ) - i := by omega
  have hd := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hj)
  rw [one_mul] at hd
  have := hf.tangent hli hij.le (by omega) hjr
  omega

lemma convex (hf : Conc (-f) l r) (hl : f l ≤ 0) (hr : f r ≤ 0)
    (hlj : l ≤ j) (hjr : j ≤ r) : f j ≤ 0 := by
  rcases hlj.eq_or_lt with rfl | hlj'
  · exact hl
  rcases hjr.eq_or_lt with rfl | hjr'
  · exact hr
  rcases le_total (f (j-1)) (f j) with hh | hh
  · have hs := hf (j-1) (by omega) (by omega)
    rw [show j-1+2 = j+1 by omega, show j-1+1 = j by omega] at hs
    simp only [Pi.neg_apply] at hs
    have hu := decreasing hf hlj hjr' le_rfl (by simp only [Pi.neg_apply]; omega)
    simp only [Pi.neg_apply] at hu
    omega
  · have hu := increasing hf le_rfl hlj' hjr (by simp only [Pi.neg_apply]; omega)
    simp only [Pi.neg_apply] at hu
    omega

lemma tilted {g : ℕ → ℤ} (hf : Conc f 0 k) (hg : Conc (-f) k 4095)
    (m c : ℤ) (he : ∀ j, g j = f j + c - (j:ℤ)*m) :
    Conc g 0 k ∧ Conc (-g) k 4095 := by
  constructor
  · intro j hj hj'
    simp only [he,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    linarith only [hf j hj hj']
  · intro j hj hj'
    have hh := hg j hj hj'
    simp only [Pi.neg_apply,he,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at hh ⊢
    linarith only [hh]

lemma short (hf : Conc f 0 3092) (hi : i ≤ 275) (hij : j < i)
    (h₁ : f (i-1) ≤ 0) (h₂ : 2 ≤ i → f (i-2) ≤ f (i-1)) : f j ≤ 0 := by
  rcases eq_or_lt_of_le (show j ≤ i-1 by omega) with rfl | h
  · exact h₁
  have hh := h₂ (by omega)
  exact (increasing hf (Nat.zero_le _) h (by omega) hh).trans (hh.trans h₁)

lemma long (hf : Conc f 0 3092) (hg : Conc (-f) 3092 4095)
    (hi : i ≤ 4096) (hji : j < i) (hjw : j ≠ w)
    (hw : w < 3092) (hp : 0 ≤ f w) (hm : f (w-1) ≤ 0)
    (hn : w+1 < i → f (w+1) ≤ 0) (he : 3093 < i → f (i-1) ≤ 0) :
    f j ≤ 0 := by
  rcases lt_or_gt_of_ne hjw with hlt | hgt
  · exact (increasing hf (Nat.zero_le _) hlt hw.le (hm.trans hp)).trans hm
  have hh := hn (by omega)
  have hc : ∀ a, w < a → a ≤ 3092 → f a ≤ 0 := fun _ h h' =>
    (decreasing hf (Nat.zero_le _) h h' (hh.trans hp)).trans hh
  rcases le_total j 3092 with h | h
  · exact hc j hgt h
  rcases h.eq_or_lt with rfl | h'
  · exact hc _ hw le_rfl
  exact convex (r := i-1) (l := 3092)
    (fun p hp hq => hg p hp (by omega)) (hc _ hw le_rfl) (he (by omega)) h (by omega)

lemma right (hf : Conc f 0 3097) (hg : Conc (-f) 3097 4095)
    (hi : i < 275) (hij : i + 2 ≤ j) (hj : j < 4096)
    (h₁ : f (i+2) ≤ 0) (h₂ : f (i+3) ≤ f (i+2)) (h₃ : f 4095 ≤ 0) : f j ≤ 0 := by
  have hh : ∀ a, i+2 ≤ a → a ≤ 3097 → f a ≤ 0 := by
    intro a ha ha'
    rcases ha.eq_or_lt with rfl | h
    · exact h₁
    exact (decreasing hf (Nat.zero_le _) h ha' h₂).trans (h₂.trans h₁)
  rcases le_total j 3097 with h | h
  · exact hh _ hij h
  exact convex hg (hh _ (by omega) le_rfl) h₃ h (by omega)

end Sharp.FO.Small.Row
