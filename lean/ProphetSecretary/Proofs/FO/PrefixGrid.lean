module

public import ProphetSecretary.Proofs.FO.PrefixPoint
public import ProphetSecretary.Proofs.FO.SpeedsBounds

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology

namespace Sharp.FO.Loss
variable {n : ℕ} {a : Fin n → ℝ} {X : Family n}

lemma t_cont : Continuous t₀ := by unfold t₀; fun_prop

lemma t_strict : StrictMonoOn t₀ (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) t_cont.continuousOn ?_
  rw [interior_Ici]
  intro x hx
  have h : HasDerivAt t₀ (x*exp (-x)) x := by
    convert (((hasDerivAt_id' x).const_add (1:ℝ)).mul
      ((hasDerivAt_id' x).neg.exp)).const_sub (1:ℝ) using 1
    · rfl
    · simp only [Pi.neg_apply]
      ring
  rw [h.deriv]
  exact mul_pos hx (exp_pos _)

lemma t_exists {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : ∃ s > 0, t₀ s = t := by
  have hlim : Tendsto t₀ atTop (𝓝 1) := by
    unfold t₀
    simpa only [pow_one, add_mul, one_mul, add_zero, sub_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.add
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).const_sub 1
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hlim.eventually (lt_mem_nhds ht.2))).exists
  obtain ⟨s,hs,he⟩ := intermediate_value_Ioo hb t_cont.continuousOn
    (show t ∈ Ioo (t₀ 0) (t₀ b) from ⟨by simpa [t₀] using ht.1, hb'⟩)
  exact ⟨s,hs.1,he⟩

def row (r : Grid) (t : ℝ) := sSup {i : ℕ | i ≤ r.m ∧ t₀ (r.x i) ≤ t}

def stop (r : Grid) (i : ℕ) := if i ≤ r.m then t₀ (r.x i) else 1

lemma x_nonneg {r : Grid} {i : ℕ} (hi : i ≤ r.m) : 0 ≤ r.x i := by
  rw [← r.start]
  exact r.inc.monotoneOn (mem_Iic.mpr (Nat.zero_le _)) (mem_Iic.mpr hi) (Nat.zero_le _)

lemma stop_mem (r : Grid) (i : ℕ) : stop r i ∈ Icc (0:ℝ) 1 := by
  unfold stop
  split
  next h => exact Cert.t₀_bounds (x_nonneg h)
  next => simp

lemma stop_mono (r : Grid) : Monotone (stop r) := by
  intro i j h
  by_cases hj : j ≤ r.m
  · have hi := h.trans hj
    rw [stop, stop, ite_eq_left hi, ite_eq_left hj]
    exact t_strict.monotoneOn (x_nonneg hi) (x_nonneg hj)
      (r.inc.monotoneOn (mem_Iic.mpr hi) (mem_Iic.mpr hj) h)
  · conv_rhs => rw [stop, ite_eq_right hj]
    exact (stop_mem r i).2

lemma row_on {r : Grid} {i : ℕ} (hi : i ≤ r.m) {t : ℝ}
    (ht : t ∈ Ioo (stop r i) (stop r (i+1))) : row r t = i := by
  have ha : i ≤ r.m ∧ t₀ (r.x i) ≤ t := ⟨hi,by simpa [stop, hi] using ht.1.le⟩
  have hb : BddAbove {k : ℕ | k ≤ r.m ∧ t₀ (r.x k) ≤ t} := ⟨r.m,fun _ h => h.1⟩
  apply le_antisymm _ (le_csSup hb ha)
  refine csSup_le ⟨i,ha⟩ ?_
  intro k hk
  by_contra! h
  have h' := (stop_mono r (show i+1 ≤ k from h))
  conv_rhs at h' => rw [stop, ite_eq_left hk.1]
  exact ht.2.not_ge (h'.trans hk.2)

lemma row_cell {r : Grid} {i : ℕ} (hi : i ≤ r.m) {t : ℝ}
    (ht : t ∈ Ioo (stop r i) (stop r (i+1))) :
    ∃ s > 0, t₀ s = t ∧ s ∈ r.cell i := by
  obtain ⟨s,hs,he⟩ := t_exists ⟨(stop_mem r i).1.trans_lt ht.1,
    ht.2.trans_le (stop_mem r (i+1)).2⟩
  refine ⟨s,hs,he, ?_, ?_⟩
  · apply (t_strict.le_iff_le (x_nonneg hi) hs.le).mp
    rw [he]
    simpa [stop, hi] using ht.1.le
  · intro h
    apply (t_strict.le_iff_le hs.le (x_nonneg (show i+1 ≤ r.m from h))).mp
    rw [he]
    simpa [stop, show i+1 ≤ r.m from h] using ht.2.le

lemma kernel_cont {g : ℝ} (hg : g ∈ Ioo 0 1) :
    ContinuousOn (kernelP g) (Icc 0 1) :=
  continuousOn_const.div (by fun_prop) (fun _ hx => (Choice.kernel_den_pos hg hx.2).ne')

lemma kernel_primitive {g : ℝ} (hg : g ∈ Ioo 0 1) {s t : ℝ}
    (h : s ≤ t) (hs : 0 ≤ s) (ht : t ≤ 1) :
    (∫ x in s..t, (kernelP g x)^2) = kernelP g t - kernelP g s := by
  have hi : uIcc s t ⊆ Icc (0:ℝ) 1 := by rw [uIcc_of_le h]; exact Icc_subset_Icc hs ht
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    (((kernel_cont hg).pow 2).mono hi |>.intervalIntegrable)
  intro x hx
  have hd := (Choice.kernel_den_pos hg (hi hx).2).ne'
  convert (hasDerivAt_const x g).div (((hasDerivAt_id' x).const_mul g).const_sub (1:ℝ)) hd using 1
  · rfl
  rw [Pi.pow_apply]
  unfold kernelP
  field_simp
  ring

end Sharp.FO.Loss
