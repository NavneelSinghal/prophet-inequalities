module

public import ProphetSecretary.Proofs.Fixed.DirectCertCornerTime

/-! All exponential arguments at the midpoints are in the permitted range.
Rounding the rate upward before multiplying by the rank index adds at most
one unit of the fixed-point grid per rank. -/

@[expose] public section
namespace Sharp.Fixed.Cert.Direct.Sweep
open IID.Middle Table

private theorem lower {x : ℤ} (h : -(Q.scale * Q.scale) ≤ x) :
    -Q.scale ≤ x / Q.scale :=
  le_trans (by decide : -Q.scale ≤ -(Q.scale * Q.scale) / Q.scale)
    (Int.ediv_le_ediv (by decide) h)

private theorem upper {x : ℤ} (h : x ≤ Q.scale * Q.scale) :
    Q.ceil x Q.scale ≤ Q.scale := by
  have := lower (neg_le_neg h)
  unfold Q.ceil
  omega

private theorem mul_ok {q : Q} {z : ℤ}
    (hl : |q.lo| ≤ Q.scale) (hh : |q.hi| ≤ Q.scale) (hz : |z| ≤ Q.scale) :
    (q.mul (Q.exact z)).expOK = true := by
  have bound {x : ℤ} (h : |x| ≤ Q.scale) :
      -(Q.scale * Q.scale) ≤ x*z ∧ x*z ≤ Q.scale * Q.scale := by
    rw [← abs_le, abs_mul]
    exact mul_le_mul h hz (abs_nonneg _) (by decide)
  simp only [Q.expOK, Q.mul, Q.exact, min_self, max_self, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨lower (le_min (bound hl).1 (bound hh).1),
         upper (max_le (bound hl).2 (bound hh).2)⟩

private theorem rank_bounds {l : ℤ} {n j : ℕ} (hl : 0 < l) (hL : l ≤ 65*10^38)
    (hn : 0 < n) (hn' : n ≤ 1000) (hj : j ≤ n) :
    0 ≤ (atRank l n j).lo ∧ (atRank l n j).hi ≤ Q.scale := by
  have hnz : 0 < (n : ℤ) := Int.natCast_pos.mpr hn
  have hr := (Q.exact_holds l).byNat n hn
  have hd : l / (n:ℤ) ≤ Q.ceil l n := Q.val_le.mp (hr.1.trans hr.2)
  have hp := Int.ediv_nonneg hl.le hnz.le
  have hb : (n:ℤ) * Q.ceil l n ≤ l + n := by
    unfold Q.ceil
    rw [mul_neg]
    have := Int.emod_add_mul_ediv (-l) (n:ℤ)
    have := Int.emod_lt_of_pos (-l) hnz
    omega
  have hjz : (j:ℤ) ≤ (n:ℤ) := by omega
  have hc : (j:ℤ) * Q.ceil l n ≤ Q.scale := by
    refine (mul_le_mul_of_nonneg_right hjz (hp.trans hd)).trans (hb.trans ?_)
    have : 65*10^38 + 1000 ≤ Q.scale := by decide
    omega
  have hs : 0 ≤ Q.scale := by decide
  have hjs := mul_nonneg (Int.natCast_nonneg j) hs
  have hm := mul_le_mul_of_nonneg_left hd hjs
  simp only [atRank, Q.mul, Q.nat, Q.exact, Q.byNat, min_eq_left hm, max_eq_right hm,
    min_self, max_self]
  refine ⟨Int.ediv_nonneg (mul_nonneg hjs hp) hs, upper ?_⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hc hs

theorem timeOK {l a : ℤ} {w : Witness}
    (hl : 0 < l) (hL : l ≤ 65*10^38) (ha : 0 ≤ a) (hA : a ≤ Q.scale)
    (hm : 0 < w.m) (hn : 0 < w.n)
    (he : 2*(w.m:ℤ)*step w.m = Q.scale) (hn' : w.n ≤ 1000) :
    ∀ j ≤ w.n, Table.timeOK l a (atRank l w.n j) w.m = true := by
  intro j hj
  let r := atRank l w.n j
  obtain ⟨hlo,hhi⟩ := rank_bounds hl hL hn hn' hj
  have hr := atRank_holds l hn j
  have hle : r.lo ≤ r.hi := Q.val_le.mp (hr.1.trans hr.2)
  change 0 ≤ r.lo at hlo
  change r.hi ≤ Q.scale at hhi
  have hneg : r.neg.expOK = true := by
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (neg_le_neg hhi),
      decide_eq_true (by omega : -r.lo ≤ Q.scale)⟩
  refine Bool.and_eq_true_iff.mpr ⟨hneg, List.all_eq_true.mpr ?_⟩
  intro i hi
  have him := List.mem_range.mp hi
  have hd : 0 ≤ step w.m := Int.ediv_nonneg (by decide) (by omega)
  have ht : 0 ≤ stamp w.m i :=
    mul_nonneg (by omega) hd
  have ht' : stamp w.m i ≤ Q.scale := by
    rw [← he]
    exact mul_le_mul_of_nonneg_right (by omega) hd
  have hx : |-l| ≤ Q.scale := by
    have : 65*10^38 ≤ Q.scale := by decide
    rw [abs_le]
    omega
  have hex {s : ℤ} (h : |s| ≤ Q.scale) : (expArg l s).expOK = true :=
    mul_ok (q := (Q.exact l).neg) hx hx h
  have hp : (Q.exact l).positive = true := decide_eq_true hl
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · unfold uOK
    split
    · rfl
    · simp only [Bool.and_eq_true]
      exact ⟨⟨⟨hp, decide_eq_true (by omega : 0 < stamp w.m i)⟩,
        hex (by rw [abs_le]; omega)⟩, hex (by rw [abs_le]; omega)⟩
  · unfold vOK
    split
    · rfl
    · exact Bool.and_eq_true_iff.mpr ⟨hp, hex (by rw [abs_le]; omega)⟩
  · apply mul_ok (q := r.neg)
    all_goals simp only [Q.neg, abs_le]; omega

end Sharp.Fixed.Cert.Direct.Sweep
