module

public import ProphetSecretary.Proofs.Prices.OrdinaryZCompare
public import ProphetSecretary.Proofs.Games.TrialFinite
public import ProphetSecretary.Proofs.Games.MassData
public import ProphetSecretary.Prices

/-! A trial earns its surplus and pays Z for acceptance after the
distinguished clock. The sign of this expected net payment is the
first inequality of ran.tex:987. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.OrdinaryZ
open PS PS.Flow PS.Trial

variable {E : Normal} {G : Game} {B Z s : ℝ} {S : State}

def charge (E : Normal) (Z : ℝ) : Trial.Field := fun A t =>
  let x := Trial.price E.G 0 A t
  pos (E.a-x) - Z*ind (x < E.a ∧ 0 ∉ A)

theorem charge_meas (h : regular E.G B) (Z : ℝ) (A : State) :
    Measurable (charge E Z A) := by
  have hm := (Trial.continuous_price h 0 A).measurable
  have hi : MeasurableSet {t | Trial.price E.G 0 A t < E.a ∧ 0 ∉ A} :=
    (measurableSet_lt hm measurable_const).inter (measurableSet_setOfPred.mpr measurable_const)
  exact ((measurable_const.sub hm).max measurable_const).sub
    (measurable_const.mul (Measurable.ite hi measurable_const measurable_const))

theorem price_nonneg (h : regular G B) (j : ℕ) (A : State) (t : ℝ) :
    0 ≤ Trial.price G j A t := by
  let s := max 0 (min 1 t)
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hw := Game.wait_le_V (Game.bounded_subset h.1 (plus j A) hs)
  change s * G.J + G.bonus ≤ Trial.price G j A t at hw
  rw [h.2.1,add_zero] at hw
  exact (mul_nonneg hs.1 h.1.2.1).trans hw

theorem charge_bound (h : regular E.G B) (Z : ℝ) (A : State) (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
    |charge E Z A t| ≤ |E.a| + |Z| := by
  unfold charge
  dsimp only
  refine le_trans (abs_sub _ _) (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (show 0 ≤ pos (E.a-Trial.price E.G 0 A t) from le_max_right _ _)]
    exact max_le ((sub_le_self _ (price_nonneg h _ _ _)).trans (le_abs_self _)) (abs_nonneg _)
  · unfold ind; split <;> simp

private theorem empty_stream_jump (h : regular G B) (d : Trial.Field) (A : State) (s : ℝ) :
    (∫ z, jump G 0 d A s z ∂uniform.prod (ENNReal.ofReal s • G.ν)) = 0 := by
  have hp : ∀ᵐ y ∂(ENNReal.ofReal s • G.ν), 0 < y :=
    (h.2.2.2.smul ENNReal.ofReal_lt_top).2.mono fun _ hy => hy.1
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hp] with z hz
  simp [jump,hz.not_ge]

theorem single_nonneg (h : regular E.G B) (hS : (S : Set ℕ) ⊆ E.G.active)
    (hs : s ∈ Ioc 0 1)
    (ha : ∀ A ⊆ S, 0 ∉ A → ∀ u ∈ Ioc (0:ℝ) 1, 0 ≤ Trial.value E.G 0 (charge E Z) A u) :
    0 ≤ Trial.value E.G 0 (charge E Z) S s := by
  induction S using Finset.strongInductionOn generalizing s
  case _ S ih =>
    by_cases hz : 0 ∈ S
    · have hp : ∀ A, Measurable ((0 : Trial.Field) A) := fun _ => measurable_const
      have hh := step_eq h hS hs hp (charge_meas h Z) (charge_bound h Z)
      rw [hh.2.2,step,empty_stream_jump h,add_zero]
      refine add_nonneg (mul_nonneg hs.1.le (integral_nonneg_of_ae ?_)) (Finset.sum_nonneg ?_)
      · filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from
          ae_restrict_mem measurableSet_Ioc] with t ht
        refine mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (exp_pos _).le) ?_
        simp only [charge,hz,not_true_eq_false,and_false,ind,ite_false,mul_zero,sub_zero]
        exact le_max_right _ _
      intro i hi
      have := (h.1.2.2.1 i (hS hi)).1.1
      apply integral_nonneg_of_ae
      have ht : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
        rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
        exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with z hz'
      refine mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hz'.2.le) _) (exp_pos _).le) ?_
      split
      · have hsub := Finset.erase_subset i S
        exact ih _ (Finset.erase_ssubset hi) (fun _ hx => hS (hsub hx))
          ⟨mul_pos hs.1 (sub_pos.mpr hz'.2),(rem_mem hs (Ioo_subset_Ioc_self hz')).2⟩
          (fun A hA => ha A (hA.trans hsub))
      · exact le_rfl
    · exact ha S le_rfl hz s hs

theorem whole_nonneg (h : regular E.G B) (hS : (S : Set ℕ) ⊆ E.G.active)
    (ha : ∀ A ⊆ S, 0 ∉ A → ∀ u ∈ Ioc (0:ℝ) 1, 0 ≤ Trial.value E.G 0 (charge E Z) A u)
    (j : ℕ) : 0 ≤ Trial.value E.G (Trial.price E.G j) (charge E Z) S 1 := by
  have ho : (1:ℝ) ∈ Ioc 0 1 := right_mem_Ioc.mpr zero_lt_one
  have hn (A : State) (hA : A ⊆ S) (u : ℝ) (hu : u ∈ Ioc 0 1) :=
    single_nonneg h ((Finset.coe_subset.mpr hA).trans hS) hu (Z := Z)
      (fun T hT => ha T (hT.trans hA))
  refine (hn S le_rfl _ ho).trans (compare_zero h (K := |E.a|+|Z|) (f := charge E Z) hS
    (fun A _ u _ => price_nonneg h j A u) hn ?_ ?_ 1 ho)
  · intro A hA u hu
    have hh := step_eq h ((Finset.coe_subset.mpr hA).trans hS) hu
      (p := 0) (fun _ => measurable_const) (charge_meas h Z) (charge_bound h Z)
    exact ⟨hh.1,hh.2.1,hh.2.2.le⟩
  · intro A hA u hu
    have hh := step_eq h ((Finset.coe_subset.mpr hA).trans hS) hu
      (fun T => (Trial.continuous_price h j T).measurable) (charge_meas h Z) (charge_bound h Z)
    exact ⟨hh.1,hh.2.1,hh.2.2.ge⟩

end Sharp.Prices.OrdinaryZ
