module

public import ProphetSecretary.Proofs.FO.SmallRowShape
public import ProphetSecretary.Proofs.FO.SmallRowVerify

/-! Interpretation of the local tests. The winning column is handled
separately because the floor in gapAt can lose up to one unit. -/

@[expose] public section
namespace Sharp.FO.Small.Row

def raw (i k e d j : ℕ) : ℤ := (plus k e d j : ℤ) - minus i e d j

abbrev leftQ (i : ℕ) := raw i i (fastExpHi i) 1
abbrev rightQ (i e : ℕ) := raw i (i+1) e 0

lemma nonpos_iff {i k e d j : ℕ} : nonpos i k e d j = true ↔ raw i k e d j ≤ 0 := by
  rw [nonpos,Nat.ble_eq,raw,sub_nonpos]
  simp

lemma cmp_iff {i k e d a b : ℕ} :
    cmp i k e d a b = true ↔ raw i k e d a ≤ raw i k e d b := by
  rw [cmp,Nat.ble_eq,raw,raw]
  omega

variable {i j : ℕ}

lemma facts (hi : i < last) :
    (fastRowR i ≤ top i ∧ 16*fastExpHi last ≤ top i) ∧
    (if i ≤ 275 then checkShort i else checkLong i) = true ∧
    (275 ≤ i ∨ (winner i = i+1 ∧ checkRight i (fastExpHi (i+1)) = true) ∧
      checkRight i (fastExpLo (i+1)) = true) := by
  have hh := test_row hi
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,Bool.cond_eq_ite] at hh
  exact ⟨hh.1.1, hh.1.2, hh.2⟩

lemma left_sign (hi : i < last) (hji : j < i) (hne : j ≠ winner i)
    (hc : Conc (leftQ i) 0 3092) (hv : Conc (-(leftQ i)) 3092 4095) :
    leftQ i j ≤ 0 := by
  have hh := (facts hi).2.1
  by_cases h : i ≤ 275
  · rw [ite_eq_left h] at hh
    simp only [checkShort,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,nonpos_iff,cmp_iff] at hh
    exact short hc h hji (hh.1.resolve_left (by omega))
      (fun hi' => hh.2.resolve_left (by omega))
  · rw [ite_eq_right h] at hh
    simp only [checkLong,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,nonpos_iff] at hh
    obtain ⟨⟨⟨⟨hw,hp⟩,hm⟩,hn⟩,he⟩ := hh
    exact long hc hv (Nat.le_of_lt hi) hji hne (Nat.lt_succ_of_le hw)
      (sub_nonneg.mpr (by exact_mod_cast hp)) hm
      (fun h' => hn.resolve_left (not_le.mpr h')) (fun h' => he.resolve_left (not_le.mpr h'))

lemma right_sign (hi : i < 275) (hij : i < j) (hj : j < last) (hne : j ≠ winner i)
    {e : ℕ} (he : e = fastExpHi (i+1) ∨ e = fastExpLo (i+1))
    (hc : Conc (rightQ i e) 0 3097) (hv : Conc (-(rightQ i e)) 3097 4095) :
    rightQ i e j ≤ 0 := by
  obtain ⟨⟨hw,hh⟩,hl⟩ := (facts (hij.trans hj)).2.2.resolve_left hi.not_ge
  have hx : checkRight i e = true := he.elim (fun h => h.symm ▸ hh) (fun h => h.symm ▸ hl)
  simp only [checkRight,Bool.and_eq_true,nonpos_iff,cmp_iff] at hx
  exact right hc hv hi (by omega) hj hx.1.1 hx.1.2 hx.2

end Sharp.FO.Small.Row
