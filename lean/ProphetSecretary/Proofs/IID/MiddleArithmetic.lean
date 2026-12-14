module

public import ProphetSecretary.Proofs.IID.MiddleNumbers

/-! Correctness of the signed interval operations used for the middle
admission schedule. Integer division rounds down even for negative numerators.
All comparisons in the proofs concern the represented real numbers. -/

@[expose] public section
open Real Set
namespace Sharp.IID.Middle.Q

@[simp] theorem val_le {a b : ℤ} : val a ≤ val b ↔ a ≤ b := by
  rw [val, val, div_le_div_iff_of_pos_right scale_pos, Int.cast_le]

@[simp] theorem val_lt {a b : ℤ} : val a < val b ↔ a < b := by
  rw [val, val, div_lt_div_iff_of_pos_right scale_pos, Int.cast_lt]

@[simp] theorem val_zero : val 0 = 0 := by simp [val]

@[simp] theorem val_scale : val scale = 1 := div_self scale_pos.ne'

@[simp] theorem val_neg (a : ℤ) : val (-a) = -val a := by
  rw [val, Int.cast_neg, neg_div, val]

@[simp] theorem val_add (a b : ℤ) : val (a+b) = val a + val b := by
  simp only [val, Int.cast_add, add_div]

theorem val_min (a b : ℤ) : val (min a b) = min (val a) (val b) :=
  (show Monotone val from fun _ _ h => val_le.mpr h).map_min

theorem val_max (a b : ℤ) : val (max a b) = max (val a) (val b) :=
  (show Monotone val from fun _ _ h => val_le.mpr h).map_max

theorem val_ediv_le {a b : ℤ} (hb : 0 < b) : val (a/b) ≤ val a / (b:ℝ) := by
  apply (le_div_iff₀ (Int.cast_pos.mpr hb)).mpr
  rw [val, div_mul_eq_mul_div, val, div_le_div_iff_of_pos_right scale_pos, ← Int.cast_mul,
    Int.cast_le]
  exact Int.ediv_mul_le a hb.ne'

theorem le_val_ceil {a b : ℤ} (hb : 0 < b) : val a / (b:ℝ) ≤ val (ceil a b) := by
  have hu := neg_le_neg (val_ediv_le (a := -a) hb)
  simpa only [ceil, val_neg, neg_div, neg_neg] using hu

theorem exact_holds (a : ℤ) : (exact a).Holds (val a) := ⟨le_rfl, le_rfl⟩

theorem val_mul_scale (a : ℤ) : val (a*scale) = (a:ℝ) := by
  rw [val, Int.cast_mul, mul_div_cancel_right₀ _ scale_pos.ne']

theorem nat_holds (j : ℕ) : (nat j).Holds j := by
  unfold nat
  simpa only [val_mul_scale, Int.cast_natCast] using exact_holds (j * scale)

variable {a b : Q} {x y : ℝ}

theorem Holds.add (ha : a.Holds x) (hb : b.Holds y) : (a.add b).Holds (x+y) := by
  simp only [Holds, Q.add, val_add]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem Holds.neg (ha : a.Holds x) : a.neg.Holds (-x) := by
  simp only [Holds, Q.neg, val_neg]
  exact ⟨neg_le_neg ha.2, neg_le_neg ha.1⟩

theorem Holds.sub (ha : a.Holds x) (hb : b.Holds y) : (a.sub b).Holds (x-y) :=
  ha.add hb.neg

theorem Holds.subset (ha : a.Holds x) (h : a.subset b = true) : b.Holds x := by
  simp only [Q.subset, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(val_le.mpr h.1).trans ha.1, ha.2.trans (val_le.mpr h.2)⟩

theorem Holds.pos (ha : a.Holds x) (h : a.positive = true) : 0 < x := by
  apply lt_of_lt_of_le _ ha.1
  rw [← val_zero, val_lt]
  exact of_decide_eq_true h

theorem Holds.byNat (ha : a.Holds x) (j : ℕ) (hj : 0 < j) : (a.byNat j).Holds (x/j) := by
  have h : (0:ℤ) < j := Int.natCast_pos.mpr hj
  have ht := Nat.cast_nonneg (α := ℝ) j
  have hl := val_ediv_le (a := a.lo) h
  have hu := le_val_ceil (a := a.hi) h
  rw [Int.cast_natCast] at hl hu
  exact ⟨hl.trans (div_le_div_of_nonneg_right ha.1 ht), (div_le_div_of_nonneg_right ha.2 ht).trans hu⟩

private theorem fixed {u v z : ℝ} (t : ℝ) (hl : u ≤ z) (hu : z ≤ v) :
    min (t*u) (t*v) ≤ t*z ∧ t*z ≤ max (t*u) (t*v) := by
  rcases le_total 0 t with ht|ht
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl ht),
      (mul_le_mul_of_nonneg_left hu ht).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu ht),
      (mul_le_mul_of_nonpos_left hl ht).trans (le_max_left _ _)⟩

theorem val_mul (a b : ℤ) : val (a*b) / (scale:ℝ) = val a * val b := by
  rw [val, Int.cast_mul, ← div_mul_eq_div_div, val, val, div_mul_div_comm]

theorem Holds.mul (ha : a.Holds x) (hb : b.Holds y) : (a.mul b).Holds (x*y) := by
  have hs : (0:ℤ) < scale := Int.cast_pos.mp scale_pos
  have hm : Monotone (fun u : ℝ => u / (scale:ℝ)) :=
    fun _ _ h => div_le_div_of_nonneg_right h scale_pos.le
  have mn (u v : ℝ) : min u v / (scale:ℝ) = min (u/scale) (v/scale) := hm.map_min
  have mx (u v : ℝ) : max u v / (scale:ℝ) = max (u/scale) (v/scale) := hm.map_max
  have h₁ := fixed (val a.lo) hb.1 hb.2
  have h₂ := fixed (val a.hi) hb.1 hb.2
  have h₃ := fixed y ha.1 ha.2
  rw [mul_comm y x, mul_comm y (val a.lo), mul_comm y (val a.hi)] at h₃
  simp only [Holds, Q.mul]
  refine ⟨(val_ediv_le hs).trans ?_, le_trans ?_ (le_val_ceil hs)⟩
  · simp only [val_min, mn, val_mul]
    exact (min_le_min h₁.1 h₂.1).trans h₃.1
  · simp only [val_max, mx, val_mul]
    exact h₃.2.trans (max_le_max h₁.2 h₂.2)

private theorem div_lower (a : ℤ) {b : ℤ} (hb : 0 < b) :
    val (a*scale/b) ≤ val a * (val b)⁻¹ := by
  have e := val_ediv_le (a := a*scale) hb
  rw [val_mul_scale] at e
  rw [← div_eq_mul_inv]
  simpa only [val, div_div_div_cancel_right₀ scale_pos.ne'] using e

private theorem div_upper (a : ℤ) {b : ℤ} (hb : 0 < b) :
    val a * (val b)⁻¹ ≤ val (ceil (a*scale) b) := by
  have e := le_val_ceil (a := a*scale) hb
  rw [val_mul_scale] at e
  rw [← div_eq_mul_inv]
  simpa only [val, div_div_div_cancel_right₀ scale_pos.ne'] using e

theorem Holds.div (ha : a.Holds x) (hb : b.Holds y) (hp : b.positive = true) :
    (a.div b).Holds (x/y) := by
  have hl : 0 < b.lo := of_decide_eq_true hp
  have hu := hl.trans_le (val_le.mp (hb.1.trans hb.2))
  have hl' : 0 < val b.lo := by rw [← val_zero]; exact val_lt.mpr hl
  have hy := hb.pos hp
  have hm := one_div_le_one_div_of_le hy hb.2
  have hn := one_div_le_one_div_of_le hl' hb.1
  rw [one_div, one_div] at hm hn
  have hw := (fixed (val a.lo) hm hn).1
  have hz := (fixed (val a.hi) hm hn).2
  rw [min_comm] at hw
  rw [max_comm] at hz
  simp only [Holds, Q.div, val_min, val_max, div_eq_mul_inv x]
  exact ⟨(min_le_min (div_lower _ hl) (div_lower _ hu)).trans
    (hw.trans (mul_le_mul_of_nonneg_right ha.1 (inv_nonneg.mpr hy.le))),
    ((mul_le_mul_of_nonneg_right ha.2 (inv_nonneg.mpr hy.le)).trans hz).trans
      (max_le_max (div_upper _ hl) (div_upper _ hu))⟩

end Sharp.IID.Middle.Q
