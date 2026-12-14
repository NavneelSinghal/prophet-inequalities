module

public import ProphetSecretary.Proofs.IID.UpperStream

/-! Join the three decreasing polynomial pieces to obtain the ranked stream. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.IID.Upper

private theorem eq_left {l r : ℕ} (f : Coeffs)
    (h : axis l - axis r = mass l r) (hp : axis r < axis l) :
    onPiece l r f (axis r) = piece f 1 := by
  have hm := (sub_pos.mpr hp).trans_eq h
  rw [onPiece,h,div_self hm.ne']

private theorem eq_right (l r : ℕ) (f : Coeffs) :
    onPiece l r f (axis l) = piece f 0 := by
  rw [onPiece,sub_self,zero_div]

private theorem len0 : axis 0 - axis e₁ = mass 0 e₁ :=
  length (Nat.zero_le _) (by norm_num [e₁,size])

private theorem len1 : axis e₁ - axis e₂ = mass e₁ e₂ :=
  length (by norm_num [e₁,e₂]) (by norm_num [e₂,size])

private theorem len2 : axis e₂ - axis size = mass e₂ size :=
  length (by norm_num [e₂,size]) le_rfl

theorem reward_eq₂ : EqOn reward (onPiece e₂ size q2) (Icc (axis size) (axis e₂)) :=
  fun _ hz => ite_eq_left hz.2

theorem reward_eq₁ : EqOn reward (onPiece e₁ e₂ q1) (Icc (axis e₂) (axis e₁)) := by
  intro z hz
  rcases hz.1.eq_or_lt with he|he
  · subst z
    rw [reward,ite_eq_left le_rfl,eq_right,eq_left _ len1 order.2.1,joins.2]
  rw [reward,ite_eq_right he.not_ge,ite_eq_left hz.2]

theorem reward_eq₀ : EqOn reward (onPiece 0 e₁ q0) (Icc (axis e₁) (axis 0)) := by
  intro z hz
  rw [reward,ite_eq_right (order.2.1.trans_le hz.1).not_ge]
  rcases hz.1.eq_or_lt with he|he
  · subst z
    have hh : axis e₁ < axis 0 := axis_zero.symm ▸ order.2.2
    rw [ite_eq_left le_rfl,eq_right,eq_left _ len0 hh,joins.1]
  rw [ite_eq_right he.not_ge]

private theorem piece_anti {l r : ℕ} {f : Coeffs}
    (hf : bern 21 (derivative f)) (h : axis l - axis r = mass l r)
    (hp : axis r < axis l) : AntitoneOn (onPiece l r f) (Icc (axis r) (axis l)) := by
  have hm := (sub_pos.mpr hp).trans_eq h
  have hmem {z : ℝ} (hz : z ∈ Icc (axis r) (axis l)) :
      (axis l-z) / mass l r ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hz.2) hm.le,
      (div_le_one hm).mpr ((sub_le_sub_left hz.1 _).trans_eq h)⟩
  intro x hx y hy hxy
  exact (piece_strict hf).monotoneOn (hmem hy) (hmem hx)
    (div_le_div_of_nonneg_right (sub_le_sub_left hxy _) hm.le)

private theorem glue {a b c : ℝ} {f : ℝ → ℝ} (ha : a ≤ b) (hb : b ≤ c)
    (h₁ : AntitoneOn f (Icc a b)) (h₂ : AntitoneOn f (Icc b c)) :
    AntitoneOn f (Icc a c) := by
  intro x hx y hy hxy
  rcases le_total b x with h|h
  · exact h₂ ⟨h,hx.2⟩ ⟨h.trans hxy,hy.2⟩ hxy
  rcases le_total y b with g|g
  · exact h₁ ⟨hx.1,h⟩ ⟨hy.1,g⟩ hxy
  exact (h₂ ⟨le_rfl,hb⟩ ⟨g,hy.2⟩ g).trans (h₁ ⟨hx.1,h⟩ ⟨ha,le_rfl⟩ h)

theorem reward_antitone : AntitoneOn reward (Icc 0 lam) := by
  have ha : axis size < axis e₂ := by rw [axis_end]; exact order.1
  have hb : axis e₁ < axis 0 := by rw [axis_zero]; exact order.2.2
  rw [← axis_zero,← axis_end]
  exact glue ha.le (order.2.1.trans hb).le
    ((piece_anti bern2 len2 ha).congr reward_eq₂.symm)
    (glue order.2.1.le hb.le ((piece_anti bern1 len1 order.2.1).congr reward_eq₁.symm)
      ((piece_anti bern0 len0 hb).congr reward_eq₀.symm))

theorem reward_meas : Measurable reward := by
  have hm (l r : ℕ) (f : Coeffs) : Measurable (onPiece l r f) :=
    (piece_cont f).measurable.comp ((measurable_const.sub measurable_id).div_const _)
  exact Measurable.ite measurableSet_Iic (hm _ _ _)
    (Measurable.ite measurableSet_Iic (hm _ _ _) (hm _ _ _))

theorem reward_higher {z : ℝ} (hz : z ∈ Icc (0:ℝ) lam) : d < reward z := by
  have he : reward lam = piece q0 0 := by
    rw [← axis_zero,reward_eq₀ (right_mem_Icc.mpr (by rw [axis_zero]; exact order.2.2.le)),
      eq_right]
  exact starts.trans_le (he.ge.trans (reward_antitone hz (right_mem_Icc.mpr rate_pos.le) hz.2))

def stream : Ranked where
  d := d
  rate := lam
  x := reward
  hd := d_pos.le
  hr := rate_pos
  measurable := reward_meas
  anti := reward_antitone.mono Ioo_subset_Icc_self
  higher := (ae_restrict_mem measurableSet_Ioo).mono fun _ hz =>
    reward_higher (Ioo_subset_Icc_self hz)
  finite := (reward_antitone.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem reward_bound : ∃ A, ∀ z ∈ Ioo (0:ℝ) stream.rate, stream.x z ≤ A :=
  ⟨reward 0,fun _ hz => reward_antitone (left_mem_Icc.mpr rate_pos.le)
    (Ioo_subset_Icc_self hz) hz.1.le⟩

end Sharp.IID.Upper
