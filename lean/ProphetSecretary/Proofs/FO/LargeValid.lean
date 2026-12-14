module

public import ProphetSecretary.Proofs.FO.LargeOther
public import ProphetSecretary.Proofs.FO.LargeTraverse
public import ProphetSecretary.Proofs.FO.LargeGrid
public import ProphetSecretary.Proofs.FO.LargeDPSound
public import ProphetSecretary.Proofs.FO.DistinguishedConstant

@[expose] public section
noncomputable section
open Set Real

namespace Sharp.FO.Large
open Big

/-- Turn the integer checks for a single record into all the real-valued
conditions on its closed rectangle, including the tail and both endpoint
corrections in the partition recurrence. -/
theorem valid_of_pairs {r : Rect} {B c m : ℕ} {p : Params} {N : ℕ → Node} {f : ℕ → Face}
    (h : otherCheck r B c p m N f = true)
    (pairs : ∀ {i j : ℕ}, j ≤ m → i < j → basic B c (N i) (N j) = true ∧
      (i+1 < j → checkPair B c (N i) (N (i+1)) (N (j-1)) (N j) = true)) :
    r.Valid := by
  simp only [otherCheck,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hg,hc⟩,hb⟩,ht⟩ := h
  obtain ⟨v,rfl,hx,hy,hX,hd,blo,bhi,clo,chi,major⟩ :=
    gridCheck_sound r B c p m N f hg
  have sp := Constants.spos
  have cp : 0 < c := by have : 0 < scale := by decide
                        omega
  have hD : (N v.m).D = 0 := by
    simp only [constCheck,Bool.and_eq_true,Nat.beq_eq] at hc
    exact hc.1.1.1.1
  obtain ⟨q,hqa,hqB,hqc,hq,hP,tau0,gap⟩ :=
    constCheck_sound N v.polygon r.d₀ r.v₀ B c hx hd cp chi hc
  have bmax : q.B ≤ 12 := by
    rw [hqB,div_le_iff₀ sp]
    exact_mod_cast bhi
  have bmin : 2*((r.d₁:ℝ)/scale) ≤ q.B := by
    rw [hqB,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast blo) sp.le
  have threshold (i : ℕ) (hi : i ≤ v.m) :
      (N i).hb = loss (N i).b ∧
      ((N i).x = 0 ∨ (N i).b = cutNat c (N i).x (N i).P) := by
    simpa only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] using
      GridCheck.every_sound hb i (Nat.lt_succ_of_le hi)
  have cut (i : ℕ) (hi : i ≤ v.m) (pos : 0 < v.x i) :
      (N i).b = ⌊Big.cut q (v.x i)*scale⌋₊ := by
    rcases (threshold i hi).2 with e|e
    · simp [hx i hi,e] at pos
    · exact e.trans (cutNat_eq hqa hqc (hx i hi) (hP i hi) pos)
  have data : BlockData v.polygon q N B c := by
    refine ⟨hqa,hqB,bmax,hqc,hX,hx,?_,hP,cut,fun i hi => (threshold i hi).1⟩
    exact fun i hi => (v.at_node hi).trans (hy i hi)
  let D (j : ℕ) := ((N 0).D - (N j).D : ℝ)/one
  have dp (j : ℕ) (hj : j ≤ v.m) (i : ℕ) (hij : i < j) :
      D i + v.polygon.S q i j ≤ D j := by
    obtain ⟨basic,pair⟩ := pairs hj hij
    apply data.dp hj hij basic pair _ hD
    rintro rfl
    exact Nat.ble_eq.mp (GridCheck.every_sound ht i hij)
  refine ⟨⟨(r.d₀:ℝ)/scale,(r.d₁:ℝ)/scale,(r.v₀:ℝ)/scale,(r.v₁:ℝ)/scale,q,v.polygon,D⟩,
    ?_,rfl,rfl,rfl,rfl⟩
  refine ⟨div_nonneg (Nat.cast_nonneg _) sp.le,hqa,⟨bmin,bmax⟩,hq,tau0,
    by simp [D],dp,?_,gap⟩
  intro n a ha k hk covers
  exact major ha k hk covers.1.2 covers.2.2

theorem rect_valid {r : Rect} {B c : ℕ} {p : Params} {m : ℕ}
    {N : ℕ → Node} {f : ℕ → Face} {xs : List Node}
    (h : otherCheck r B c p m N f = true)
    (hdp : checkDP B c xs = true) (hm : xs.length = m+1)
    (hN : ∀ i (hi : i ≤ m), N i = xs[i]'(by omega)) : r.Valid :=
  valid_of_pairs h (fun hj hij => checkDP_sound hdp hm hN hj hij)

end Sharp.FO.Large
