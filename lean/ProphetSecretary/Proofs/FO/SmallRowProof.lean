module

public import ProphetSecretary.Proofs.FO.SmallRowSigns
public import ProphetSecretary.Proofs.FO.SmallEntry

/-! The two pieces of the row depend on j through F or F₂ plus an
affine expression. The signs in SmallRowSigns apply after subtracting
the proposed bound and multiplying by j+1 (left) or j (right). -/

@[expose] public section
namespace Sharp.FO.Small.Row

structure Checked : Prop where
  row : ∀ {i}, i ≤ last → fastRowR i = rowR i
  lo : ∀ {i}, i ≤ last → fastExpLo i = expLo i
  hi : ∀ {i}, i ≤ last → fastExpHi i = expHi i
  lc : Conc F 0 3092
  lv : Conc (-F) 3092 4095
  rc : Conc F₂ 0 3097
  rv : Conc (-F₂) 3097 4095
  tail : ∀ a b, 275 ≤ a → a ≤ b → b < last → rowR b ≤ rowR a

variable {i j : ℕ}

lemma by_affine {f g : ℕ → ℤ} {k : ℕ} (hc : Conc f 0 k) (hv : Conc (-f) k 4095)
    (hk : k ≤ 4095) (m c : ℤ) (he : ∀ j < last, g j = f j + c - (j:ℤ)*m) :
    Conc g 0 k ∧ Conc (-g) k 4095 := by
  obtain ⟨hl,hr⟩ := tilted (g := fun j => f j + c - (j:ℤ)*m) hc hv m c (fun _ => rfl)
  constructor
  · intro j hj hj'
    unfold last at he
    rw [he j (by omega),he (j+2) (by omega),he (j+1) (by omega)]
    exact hl j hj hj'
  · intro j hj hj'
    unfold last at he
    simp only [Pi.neg_apply,he j (by omega),he (j+2) (by omega),he (j+1) (by omega)]
    exact hr j hj hj'

lemma left_eq (h : Checked) (hi : i < last) (j : ℕ) (hj : j < last) :
    leftQ i j = F j +
      (100*((i:ℤ)+N)*expHi i - (top i + 100*(expHi i:ℤ) - 100)) -
      (j:ℤ)*(top i + 100*(expHi i:ℤ) - 100) := by
  rw [leftQ,raw,plus,minus,h.row hj.le,h.lo hj,h.hi hi.le,F]
  push_cast
  ring

lemma right_eq (h : Checked) (i e j : ℕ) (hj : j < last) :
    rightQ i e j = F₂ j + 100*((i:ℤ)+1+N)*e -
      (j:ℤ)*(top i + 100*(e:ℤ) - 100) := by
  rw [rightQ,raw,plus,minus,add_zero,h.row hj.le,h.lo hj.le,F₂]
  push_cast
  ring

lemma left_entry (h : Checked) (hi : i < last) (hji : j < i) (hne : j ≠ winner i) :
    entry i j ≤ top i + offset := by
  obtain ⟨hc,hv⟩ := by_affine h.lc h.lv (by decide) _ _ (left_eq h hi)
  have he := left_sign hi hji hne hc hv
  rw [left_eq h hi j (hji.trans hi)] at he
  suffices hh : (entry i j:ℤ) ≤ (top i:ℤ) + offset by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (by omega : 0 < (j:ℤ)+1)
  linarith only [entry_left hi hji,he]

lemma right_entry (h : Checked) (hi : i < 275) (hij : i < j)
    (hj : j < last) (hne : j ≠ winner i) : entry i j ≤ top i + offset := by
  have hh (e : ℕ) (he : e = fastExpHi (i+1) ∨ e = fastExpLo (i+1)) :
      F₂ j + 100*((i:ℤ)+1+N)*e - (j:ℤ)*(top i + 100*(e:ℤ) - 100) ≤ 0 := by
    obtain ⟨hc,hv⟩ := by_affine h.rc h.rv (by decide) _ _ (right_eq h i e)
    rw [← right_eq h i e j hj]
    exact right_sign hi hij hj hne he hc hv
  suffices hu : (entry i j:ℤ) ≤ (top i:ℤ) + offset by exact_mod_cast hu
  apply le_of_mul_le_mul_left _ (by omega : 0 < (j:ℤ))
  have hl := hij.trans hj
  rcases lt_or_ge j (i+1+N) with hlt | hge
  · have hx := hh _ (Or.inl rfl)
    rw [h.hi hl] at hx
    linarith only [entry_right hj hij hlt,hx]
  · have hx := hh _ (Or.inr rfl)
    rw [h.lo hl] at hx
    linarith only [entry_right_far hj hij hge,hx]

theorem bound (h : Checked) (hi : i < last) (ht : entry i (winner i) = top i + offset)
    (hj : j ≤ last) : entry i j ≤ top i + offset := by
  obtain ⟨hr,he⟩ := (facts hi).1
  rw [h.row hi.le] at hr
  rw [h.hi le_rfl] at he
  rcases hj.eq_or_lt with rfl | hj'
  · rw [entry,ite_eq_left hi,ite_eq_right (lt_irrefl _)]
    omega
  by_cases hw : j = winner i
  · rw [hw,ht]
  rcases lt_trichotomy j i with hji | rfl | hij
  · exact left_entry h hi hji hw
  · rw [entry,ite_eq_left hi,ite_eq_left hi]; omega
  rcases lt_or_ge i 275 with hlt | hge
  · exact right_entry h hlt hij hj' hw
  · rw [entry,ite_eq_left hi,ite_eq_left hj']
    exact (Nat.sub_le _ _).trans (Nat.add_le_add_right ((h.tail i j hge hij.le hj').trans hr) _)

end Sharp.FO.Small.Row
