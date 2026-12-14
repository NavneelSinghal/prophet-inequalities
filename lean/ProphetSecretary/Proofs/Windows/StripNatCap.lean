module

public import ProphetSecretary.Proofs.Windows.StripNatFinish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Compare the last probability knot with the permitted grid. The two
terms defining h are increasing, so one comparison at the start of the
time block suffices. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.NatControl
open Strip

def floorOK (r : Row) (D : Bool) (v : ℕ) :=
  if D then decide (1000*100*10^9 ≤ v*100*10^9 + (if r.bonus then 45 else 0)*1000*r.lo)
  else decide (1000*10^9 ≤ v*10^9 + 1000*r.lo)

def hOK (i v : ℕ) :=
  decide (1000*4000000 ≤ v*4000000 + 1000*150*i ∨
    1000*(4000000+1085*i) ≤ v*(4000000+1085*i) + 1000*277*i)

def capOK (r : Row) (D : Bool) (i x : ℕ) :=
  let v := x/2
  Nat.ble 1000 v ||
    ((!D || Nat.ble (4000*r.hi) (i*10^9)) && (floorOK r D v || hOK i v))

variable {r : Row} {D : Bool} {v i l j : ℕ}

theorem floor_le (hf : floorOK r D v = true) :
    1000*(1-(if D then coeff r.bonus * val r.lo else val r.lo)) ≤ (v:ℝ) := by
  cases D
  · have h : 1000*(10:ℝ)^9 ≤ v*10^9 + 1000*(r.lo:ℝ) := by
      exact_mod_cast of_decide_eq_true hf
    norm_num [val] at h ⊢
    linarith
  · unfold floorOK at hf
    simp only at hf
    cases hb : r.bonus <;> simp only [hb,Bool.false_eq_true,↓reduceIte] at hf
    · have h : 1000*100*(10:ℝ)^9 ≤ v*100*10^9 + 0*1000*(r.lo:ℝ) := by exact_mod_cast of_decide_eq_true hf
      simp only [coeff,Bool.false_eq_true,↓reduceIte,zero_mul,sub_zero,mul_one]
      linarith only [h]
    · have h : 1000*100*(10:ℝ)^9 ≤ v*100*10^9 + 45*1000*(r.lo:ℝ) := by exact_mod_cast of_decide_eq_true hf
      norm_num [val,coeff,hb] at h ⊢
      linarith

theorem h_le (hi : l ≤ i) (hh : hOK l v = true) :
    1000*(1-h ((i:ℝ)/4000)) ≤ v := by
  have he : (l:ℝ) ≤ i := by exact_mod_cast hi
  unfold hOK at hh
  rcases of_decide_eq_true hh with hl|hr
  · have ha : 1000*(4000000:ℝ) ≤ v*4000000 + 1000*150*(l:ℝ) := by exact_mod_cast hl
    have hc : 0.150*((i:ℝ)/4000) ≤ h ((i:ℝ)/4000) := le_max_left _ _
    linarith
  · have ha : 1000*(4000000+1085*(l:ℝ)) ≤ v*(4000000+1085*(l:ℝ)) + 1000*277*l := by
      exact_mod_cast hr
    have hm : 0.277*((l:ℝ)/4000)/(1+1.085*((l:ℝ)/4000)) ≤
        0.277*((i:ℝ)/4000)/(1+1.085*((i:ℝ)/4000)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hd : (1000-(v:ℝ))/1000 ≤ 0.277*((l:ℝ)/4000)/(1+1.085*((l:ℝ)/4000)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [ha]
    have hc := (hd.trans hm).trans (show _ ≤ h ((i:ℝ)/4000) from le_max_right _ _)
    linarith only [hc]

theorem permit_le (p : Input) {x : ℕ} (hi : l ≤ i) (hc : capOK r D l x = true)
    (hj : (p.full r).permit D i j) : 2*j ≤ x := by
  suffices j ≤ x/2 by omega
  unfold capOK at hc
  simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at hc
  rcases hc with hw|⟨hs,hf⟩
  · exact hj.1.trans hw
  have hz : (1000:ℝ)*(1-max (if D then coeff r.bonus*val r.lo else val r.lo)
      (h ((i:ℝ)/4000))) ≤ (x/2:ℕ) := by
    rcases hf with h₁|h₂
    · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_left _ _) _) (by norm_num)).trans
        (floor_le h₁)
    · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_right _ _) _) (by norm_num)).trans
        (h_le hi h₂)
  cases D
  · have hu := hj.2
    change j ≤ ⌈(↑(1000:ℕ):ℝ)*(1-max (val r.lo) (h ((i:ℝ)/4000)))⌉₊ at hu
    exact hu.trans (Nat.ceil_le.mpr (by norm_num at hz ⊢; exact hz))
  · have hs' : 4000*r.hi ≤ i*10^9 := by
      exact (hs.resolve_left (by decide)).trans (Nat.mul_le_mul_right _ hi)
    have ht : (p.full r).q₁ ≤ (p.full r).t i := by
      change val r.hi ≤ (i:ℝ)/↑(4000:ℕ)
      have hs'' : 4000*(r.hi:ℝ) ≤ (i:ℝ)*10^9 := by exact_mod_cast hs'
      norm_num [val] at hs'' ⊢
      linarith
    have hu := hj.2
    simp only at hu
    apply (hu.2 ht).trans
    apply Nat.ceil_le.mpr
    change (↑(1000:ℕ):ℝ)*(1-max (coeff r.bonus*val r.lo) (h ((i:ℝ)/4000))) ≤ _
    norm_num at hz ⊢
    exact hz

def caps (r : Row) (D : Bool) : ℕ → List Band → Bool
  | _, [] => true
  | e, b :: bs => capOK r D (e-b.s) (b.knot b.n) && caps r D (e-b.s) bs

theorem covers {e : ℕ} {u : Tick} {bs : List Band} (p : Input)
    (hc : caps r D e bs = true) (hu : lookup e i bs = some u)
    (hj : (p.full r).permit D i j) :
    (p.full r).u j ≤ u.b.pos u.b.n := by
  induction bs generalizing e with
  | nil => simp [lookup] at hu
  | cons b bs ih =>
    rw [caps,Bool.and_eq_true] at hc
    rw [lookup] at hu
    split at hu
    · exact ih hc.2 hu
    next h =>
      split at hu
      next =>
        cases hu
        exact (Band.compare_grid (a:=p.full r) rfl).mpr
          (permit_le p (le_of_not_gt h) hc.1 hj)
      next => contradiction

def Fees (a : Test) (D : Bool) (bs : List Band) : Prop :=
  ∀ i < a.m, ∀ u, lookup a.m i bs = some u →
    ∀ j, 0 < j → a.permit D i j →
      let c := u.b.readFee (a.u j) u.b.n
      a.charge D i j ≤ line u.v c.first c.last ∧
      c.credit ≤ u.b.s*(1-a.u j)*a.debit i j

theorem prices_of_fees {bs : List Band} {p : Input}
    (hc : caps r D 4000 bs = true) (hf : Fees (p.full r) D bs) :
    Prices (p.full r) D bs := by
  intro i hi u hu j hj h
  exact ⟨covers p hc hu h,hf i hi u hu j hj h⟩

end Sharp.Windows.StripDP.NatControl
