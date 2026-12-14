module

public import ProphetSecretary.Proofs.Windows.Survival

/-! The positivity step of win:exist. We compare the product derivative
for the new lengths against the integrals with the old factors, then
exclude a last zero by continuity of the minimum factor. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Length
open Percentile

variable {n : ℕ} {A C : System n} {M : ℝ}

def primitive (A : System n) (i : Fin n) (x : ℝ) :=
  ∫ v in (0:ℝ)..x, A.others i v

lemma score_total (A : System n) (hn : 0 < n) (hX : ∀ i, Offer (A.X i)) :
    ∑ i, ∫ u, A.Q i u ∂uniform = 1 := by
  have eq := Key.integrate_rank A hn hX (fun _ => 1) measurable_const
    ⟨1, fun _ _ => by simp⟩
  simpa [measureReal_def] using eq.symm

lemma B_le_one (A : System n) (i : Fin n) (x : ℝ) : A.B i x ≤ 1 :=
  sub_le_self _ (integral_nonneg (fun _ => le_max_right _ _))

/-- The comparison integral equals g when each new length has been
computed using the old survival factors. This also applies at a fixed point. -/
lemma old_integrals (hn : 0 < n) (hX : ∀ i, Offer (A.X i))
    (hM : 0 ≤ M) (hA : Bounded A M) (hC : Bounded C M)
    (he : ∀ i x, x ∈ unit → primitive C i (A.length i x) = A.g*x) :
    (∑ i, ∫ v in (0:ℝ)..M, C.others i v * density A i v) = A.g := by
  calc
    _ = ∑ i, A.g * ∫ u, A.Q i u ∂uniform := by
      apply Finset.sum_congr rfl
      intro i _
      unfold density
      rw [tail_integral (hA.meas i) (hC.others_cont i) hM, ← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun u => ?_
      simp only [Function.comp_apply, min_eq_right (hA.bound i u).2,
        max_eq_right (hA.bound i u).1]
      exact he i _ (Key.score_unit A hX i u)
    _ = _ := by rw [← Finset.mul_sum, score_total A hn hX, mul_one]

lemma B_compare (hA : Bounded A M) (hC : Bounded C M)
    (hd : ∀ i u, C.length i (C.Q i u) ≤ A.length i (A.Q i u)) (i : Fin n) (v : ℝ) :
    A.B i v ≤ C.B i v := by
  exact sub_le_sub_left (integral_mono (hC.pos_int i v) (hA.pos_int i v)
    fun u => max_le_max (sub_le_sub_right (hd i u) v) le_rfl) _

lemma others_compare (hA : Bounded A M) (hC : Bounded C M)
    (hd : ∀ i u, C.length i (C.Q i u) ≤ A.length i (A.Q i u)) (i : Fin n) (v : ℝ)
    (hpos : ∀ j, 0 ≤ A.B j v) : A.others i v ≤ C.others i v :=
  Finset.prod_le_prod₀ (fun j _ => hpos j) (fun j _ => B_compare hA hC hd j v)

lemma product_lower (hn : 0 < n) (hX : ∀ i, Offer (A.X i))
    (hA : Bounded A M) (hC : Bounded C M)
    (he : ∀ i x, x ∈ unit → primitive C i (A.length i x) = A.g*x)
    (hd : ∀ i u, C.length i (C.Q i u) ≤ A.length i (A.Q i u))
    (hp : ∀ j, 0 < C.B j 0) {a : ℝ} (ha : a ∈ Icc 0 M) (hb : ∀ j, 0 ≤ A.B j a) :
    1 - A.g ≤ A.S a := by
  suffices 1 - A.S a ≤ A.g by linarith
  rw [hA.product_identity a]
  refine le_trans ?_ (old_integrals hn hX (ha.1.trans ha.2) hA hC he).le
  apply Finset.sum_le_sum
  intro i _
  refine (intervalIntegral.integral_mono_on ha.2
    ((density_int A i _ _).continuousOn_mul (hA.others_cont i).continuousOn)
    ((density_int A i _ _).continuousOn_mul (hC.others_cont i).continuousOn) ?_).trans ?_
  · intro v hv
    exact mul_le_mul_of_nonneg_right
      (others_compare hA hC hd i v (fun j => (hb j).trans (hA.B_mono j hv.1)))
      (density_unit A i v).1
  · apply intervalIntegral.integral_mono_interval ha.1 ha.2 le_rfl _
      ((density_int A i _ _).continuousOn_mul (hC.others_cont i).continuousOn)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact mul_nonneg (Finset.prod_nonneg fun j _ => (hp j).le.trans (hC.B_mono j hv.1.le))
      (density_unit A i v).1

lemma positive (hn : 0 < n) (hX : ∀ i, Offer (A.X i)) (hg : A.g < 1)
    (hM : 0 ≤ M) (hA : Bounded A M) (hC : Bounded C M)
    (he : ∀ i x, x ∈ unit → primitive C i (A.length i x) = A.g*x)
    (hd : ∀ i u, C.length i (C.Q i u) ≤ A.length i (A.Q i u))
    (hp : ∀ j, 0 < C.B j 0) :
    (∀ i, 0 < A.B i 0) ∧ 1 - A.g ≤ A.S 0 := by
  have nonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let m := fun x => Finset.univ.inf' nonempty (fun i => A.B i x)
  have hc : Continuous m := Continuous.finset_inf'_apply nonempty
    (fun i _ => (hA.B_lipschitz i).continuous)
  have h1 : m M = 1 := by simp [m, hA.B_end]
  have h0 : 0 < m 0 := by
    by_contra! h
    obtain ⟨a, ha, heq⟩ := intermediate_value_Icc hM hc.continuousOn
      (show (0:ℝ) ∈ Icc (m 0) (m M) from ⟨h, zero_le_one.trans h1.ge⟩)
    have hpos : 0 < A.S a := (sub_pos.mpr hg).trans_le
      (product_lower hn hX hA hC he hd hp ha
        (fun i => heq.ge.trans (Finset.inf'_le _ (Finset.mem_univ i))))
    obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' nonempty (fun i => A.B i a)
    exact hpos.ne' (Finset.prod_eq_zero hi (hmin.symm.trans heq))
  have hpos : ∀ i, 0 < A.B i 0 :=
    fun i => h0.trans_le (Finset.inf'_le _ (Finset.mem_univ i))
  exact ⟨hpos, product_lower hn hX hA hC he hd hp ⟨le_rfl, hM⟩ (fun i => (hpos i).le)⟩

end Sharp.Windows.Length
