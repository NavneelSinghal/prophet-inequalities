module

public import ProphetSecretary.Proofs.Common.PackedOrder
public import ProphetSecretary.Proofs.Fixed.DirectSweep

/-! One packed comparison certifies the lower bounds for a block of ranks
at a common mark. Each correction and target is stored with a unit shift.
The low 144 bits of each shifted product contain the exact rounded correction. -/

@[expose] public section
namespace Sharp.Fixed.Cert.Direct.PackedRank
open IID.Middle PackedOrder
set_option exponentiation.threshold 512

def S : ℕ := 10^40

private theorem low_div (x k : ℕ) :
    x / 2^k % 2^144 = x % (2^k*2^144) / 2^k := by
  rw [Nat.mod_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (Nat.mod_lt x (by positivity : 0 < 2^k)), Nat.zero_add]

theorem shift_mask {k n : ℕ} {f : ℕ → ℕ} (hk : k ≤ 10)
    (hf : ∀ j < n, f j < 2^144) :
    (pack (2^320) n f >>> k) &&& pack (2^320) n (fun _ => 2^144-1) =
      pack (2^320) n (fun j => f j / 2^k) := by
  rw [Nat.shiftRight_eq_div_pow]
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have hp : (0:ℕ) < 2^320 := by decide
    have h := hf 0 (Nat.zero_lt_succ n)
    have hd : 2^k * 2^144 ∣ (2:ℕ)^320 := by
      rw [← pow_add]
      exact pow_dvd_pow _ (by omega)
    have hm : f 0 < 2^k*2^144 :=
      h.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
    rw [pack,pack,pack]
    refine (Nat.mod_add_div _ (2^320)).symm.trans ?_
    congr 1
    · rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by decide : (2:ℕ)^144-1 < 2^320),
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : (2:ℕ)^144 ∣ 2^320),
        low_div, ← Nat.mod_mod_of_dvd _ hd, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : f 0 < 2^320), Nat.mod_eq_of_lt hm]
    · rw [Nat.and_div_two_pow, Nat.div_div_eq_div_mul, Nat.mul_comm (2^k),
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt (by omega : f 0 < 2^320),
        Nat.div_eq_of_lt (by decide : (2:ℕ)^144-1 < 2^320), Nat.zero_add, Nat.zero_add]
      exact congrArg (fun z => 2^320*z)
        (ih (f:=fun i => f (i+1)) fun i hi => hf _ (Nat.succ_lt_succ hi))

def mark (n k i x m d target extra raw : ℕ) :=
  let rep := ones 320 n
  let corr := ((i*extra) >>> k) &&& ((2^144-1)*rep)
  let left := (S*m)*(target + d*rep)
  let right := raw + (S*m)*(corr + (S-x)*rep)
  cmp left right (2^319*rep)

theorem mark_le {n k i x m d : ℕ} {target extra raw : ℕ → ℕ}
    (hk : k ≤ 10) (he : ∀ j < n, i * extra j < 2^144)
    (ha : ∀ j < n, S*m*(target j + d) < 2^319)
    (hb : ∀ j < n, raw j + S*m*(i*extra j / 2^k + (S-x)) < 2^319)
    (h : mark n k i x m d (pack (2^320) n target) (pack (2^320) n extra)
        (pack (2^320) n raw) = true) :
    ∀ j < n, S*m*(target j + d) ≤ raw j + S*m*(i*extra j / 2^k + (S-x)) := by
  have hw : 0 < (320:ℕ) := by decide
  simp only [mark,repeat_eq hw,pack_mul,shift_mask hk he,pack_add] at h
  exact cmp_sound (w:=319) ha hb h

private theorem correction {k i step e : ℕ} {q : Q}
    (hs : 2^k * step = S) (hp : 0 < step) (he : (e:ℤ) = q.lo + Q.scale)
    (hq : q.lo ≤ q.hi) :
    (↑(i*e / 2^k) : ℤ) =
      (q.mul (Q.exact (↑(i*step)))).lo + ↑(i*step) := by
  have hd : (2:ℤ)^k * step = Q.scale := by
    change _ = (S:ℤ)
    exact_mod_cast hs
  have hlo : q.lo * ↑(i*step) ≤ q.hi * ↑(i*step) :=
    mul_le_mul_of_nonneg_right hq (by positivity)
  simp only [Q.mul,Q.exact,min_self,min_eq_left hlo]
  rw [Int.natCast_ediv,Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat,
    ← Int.mul_ediv_mul_of_pos_left _ _ (Int.natCast_pos.mpr hp), hd, he,
    ← Int.add_mul_ediv_right _ _ (by decide : Q.scale ≠ 0)]
  push_cast
  congr 1
  ring

theorem total_le {k i step e m t d raw : ℕ} {q : Q} {v : ℤ}
    (hs : 2^k * step = S) (hp : 0 < step) (hi : i ≤ 2^k) (hm : 0 < m)
    (he : (e:ℤ) = q.lo + Q.scale) (hq : q.lo ≤ q.hi) (hv : (raw:ℤ) ≤ v)
    (h : S*m*(t+d) ≤ raw + S*m*(i*e / 2^k + (S-i*step))) :
    (t:ℤ) - Q.scale ≤ Sweep.total m q ↑(i*step) v - d := by
  have hx : i*step ≤ S := (Nat.mul_le_mul_right step hi).trans_eq hs
  have hd : 0 < Q.scale * (m:ℤ) :=
    mul_pos (by decide) (Int.natCast_pos.mpr hm)
  have hh := Int.ofNat_le.mpr h
  rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_add,Int.natCast_add,
    Int.natCast_mul,Int.natCast_mul,Int.natCast_add,Int.ofNat_sub hx,
    show (S:ℤ) = Q.scale by decide, correction hs hp he hq,
    mul_comm (Q.scale * (m:ℤ)), mul_comm (Q.scale * (m:ℤ))] at hh
  have ht := (Int.le_ediv_iff_mul_le hd).mpr hh
  rw [Int.add_mul_ediv_right _ _ hd.ne'] at ht
  have := Int.ediv_le_ediv hd hv
  unfold Sweep.total
  omega

open Table DirectCheck

/-- Convert one lane's mark comparison to the real inequality used by Corner.
The sweep supplies a lower bound on the unrounded midpoint gain sum. -/
theorem grid_le {g : Grid} {w : Witness} {l a : ℤ} {j i k stride e t d raw : ℕ}
    (hg : g.ok = true) (hm : 0 < w.m) (hn : 0 < w.n)
    (hmid : 2*(w.m:ℤ)*step w.m = Q.scale)
    (ht : timeOK l a (atRank l w.n j) w.m = true)
    (hi : i ≤ g.n) (hn' : g.n = 2^k) (hs : 2^k * stride = S) (hp : 0 < stride)
    (hx : g.edge i = ↑(i*stride)) (hd : g.edgeLoss i = d)
    (he : (e:ℤ) = (correctionTerm (atRank l w.n j)).lo + Q.scale)
    (hq : (correctionTerm (atRank l w.n j)).lo ≤ (correctionTerm (atRank l w.n j)).hi)
    (hv : (raw:ℤ) ≤ (((Sweep.order l a w.m).map (Sweep.Tag.probe (atRank l w.n j))).map
      (Sweep.Probe.gain (g.edge i))).sum)
    (h : S*w.m*(t+d) ≤ raw + S*w.m*(i*e / 2^k + (S-i*stride))) :
    Q.val ((t:ℤ)-Q.scale) ≤
      timeValue (Q.val l) (Q.val a) (node (Q.val l) w.n j) ((g.cells hg).edge i) w.m -
        (g.cells hg).D ((g.cells hg).edge i) := by
  have hh := total_le hs hp (hi.trans_eq hn') hm he hq hv h
  rw [← hx, ← hd] at hh
  refine (Q.val_le.mpr hh).trans ?_
  rw [val_sub]
  exact sub_le_sub (Sweep.time_le hm hmid (atRank_holds l hn j) ht _) (g.debit hg hi)

end Sharp.Fixed.Cert.Direct.PackedRank
