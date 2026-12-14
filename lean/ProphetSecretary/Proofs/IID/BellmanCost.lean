module

public import ProphetSecretary.Proofs.IID.BellmanPath
public import ProphetSecretary.Proofs.IID.BellmanPrimitive

/-! The stream gain up to a given time. Split at the anchor if it has
already arrived, and use the first Bellman equation on the last piece. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Ranked

variable {I : Ranked} {s t a : ℝ} {v w : ℝ → ℝ} {q : Bool}

theorem measurable_comp_unit {α : Type} [MeasurableSpace α] {f : ℝ → ℝ} {x : α → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hx : Measurable x) (hb : ∀ z, x z ∈ Icc 0 1) :
    Measurable (fun z => f (x z)) := by
  let c := fun z : ℝ => max 0 (min 1 z)
  have hc : Continuous (f ∘ c) := hf.comp_continuous (by unfold c; fun_prop)
    (fun z => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
  convert hc.measurable.comp hx using 1
  funext z
  simp [c,min_eq_right (hb z).2,max_eq_right (hb z).1]

theorem measurable_unit {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Measurable ((Icc (0:ℝ) 1).indicator f) := by
  let c := fun z : ℝ => max 0 (min 1 z)
  have hc : Measurable (fun z => f (c z)) :=
    measurable_comp_unit hf (by unfold c; fun_prop)
      (fun z => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
  convert hc.indicator (measurableSet_Icc (a := 0) (b := 1)) using 1
  funext z
  by_cases hz : z ∈ Icc (0:ℝ) 1
  · simp [hz,c,min_eq_right hz.2,max_eq_right hz.1]
  · simp [hz]

theorem quote_meas (h : I.equations v w) (hs : s ∈ Ioc (0:ℝ) 1) (q : Bool) (t : ℝ) :
    Measurable (I.quote v w s q t) := by
  have hm : Measurable (fun z => if q = true ∧ z < t then
      (Icc (0:ℝ) 1).indicator (I.ut w s) z else (Icc (0:ℝ) 1).indicator (vt v s) z) :=
    Measurable.ite (show MeasurableSet {z : ℝ | q = true ∧ z < t} from
    (measurableSet_eq_fun measurable_const measurable_const).inter measurableSet_Iio) (measurable_unit (ut_cont h hs))
    (measurable_unit (vt_cont h hs))
  convert hm using 1
  funext z
  simp only [quote,priceAt,Set.indicator]
  split_ifs <;> rfl

theorem quote_nn (h : I.equations v w) (hs : s ∈ Ioc (0:ℝ) 1) (q : Bool) (t : ℝ)
    (z : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) : 0 ≤ I.quote v w s q t z := by
  have hz' := Ioc_subset_Icc_self hz
  have hx := rem_mem hs hz'
  have hn := I.nonneg h _ hx
  rw [quote_eq hz',priceAt]
  split
  · unfold ut
    split
    · exact I.hd
    · exact div_nonneg hn.2 hx.1
  · exact hn.1

theorem cost_split (h : I.equations v w) (hs : s ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (q : Bool) (ha : a ∈ Icc (0:ℝ) 1) :
    let l := if q then min t a else 0
    I.cost s (I.quote v w s q t) a = I.K w s l + (vt v s l - vt v s a) := by
  intro l
  let g := PS.Flow.gain (I.μ s)
  have hc : Continuous g := PS.Flow.gain_cont _ (I.int_μ _)
  have hl : l ∈ Icc (0:ℝ) a := by
    unfold l
    split <;> simp [ht.1.le,ha.1]
  have hl' : l ∈ Icc (0:ℝ) 1 := ⟨hl.1,hl.2.trans ha.2⟩
  have h1 : (fun z => g (I.quote v w s q t z)) =ᵐ[volume.restrict (uIoc 0 l)]
      (fun z => g (I.ut w s z)) := by
    rw [uIoc_of_le hl.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne t)]
      with z hz hn
    rw [quote_eq ⟨hz.1.le,hz.2.trans hl'.2⟩,priceAt,ite_eq_left]
    cases q
    · exact (hz.1.not_ge hz.2).elim
    · exact ⟨rfl,lt_of_le_of_ne (hz.2.trans (min_le_left _ _)) hn⟩
  have h2 : (fun z => g (I.quote v w s q t z)) =ᵐ[volume.restrict (uIoc l a)]
      (fun z => g (vt v s z)) := by
    rw [uIoc_of_le hl.2]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [quote_eq ⟨hl.1.trans hz.1.le,hz.2.trans ha.2⟩,priceAt,ite_eq_right]
    rintro ⟨rfl,hz'⟩
    exact hz.1.not_ge (le_min hz'.le hz.2)
  have hu : IntervalIntegrable (fun z => g (I.ut w s z)) volume 0 l :=
    ((hc.comp_continuousOn (ut_cont h hs)).mono (by
      rw [uIcc_of_le hl.1]; exact Icc_subset_Icc_right hl'.2)).intervalIntegrable
  have hv : IntervalIntegrable (fun z => g (vt v s z)) volume l a :=
    ((hc.comp_continuousOn (vt_cont h hs)).mono (by
      rw [uIcc_of_le hl.2]; exact Icc_subset_Icc hl.1 ha.2)).intervalIntegrable
  rw [vt_change h hs hl' ha]
  exact ((intervalIntegral.integral_add_adjacent_intervals
    (hu.congr_ae h1.symm) (hv.congr_ae h2.symm)).symm).trans
      (congrArg₂ (· + ·) (intervalIntegral.integral_congr_ae_restrict h1)
        (intervalIntegral.integral_congr_ae_restrict h2))

@[simp] theorem K_zero (I : Ranked) (w : ℝ → ℝ) (s : ℝ) : I.K w s 0 = 0 := by
  simp [K,cost]

end Sharp.IID.Ranked
