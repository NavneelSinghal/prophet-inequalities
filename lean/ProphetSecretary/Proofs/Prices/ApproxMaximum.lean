module

public import ProphetSecretary.Proofs.Prices.ApproxData
public import ProphetSecretary.Proofs.Games.SlotsMaximum

/-! Replacing the tail by its maximum and the stream by independent slots
preserves the law of the maximum at every nonzero approximation size. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Approx
open Game PS.Slots
variable {E : Normal}

private theorem label_eq (h : E.valid) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    labelCDF (base E n) x = labelCDF E.ordinary x := by
  have := clocks_prob (ordinary_bound h)
  have := clocks_prob (tail_bound h n)
  have := (tail_offer h n).1.1
  let f (i : ℕ) := E.ordinary.clocks i (below E.ordinary x i)
  let a (i : ℕ) := if i ≤ n then f i else 1
  let b (i : ℕ) := (tail E n).clocks i (below (tail E n) x i)
  let p := (tail E n).sample.map (tail E n).M (Iic x)
  let d (i : ℕ) := if i = 0 then p else 1
  have ha (i : ℕ) : a i ≤ 1 := by unfold a; split; exact prob_le_one; exact le_rfl
  have hb (i : ℕ) : b i ≤ 1 := prob_le_one
  have hd (i : ℕ) : d i ≤ 1 := by unfold d; split; exact prob_le_one; exact le_rfl
  have he : labelCDF E.ordinary x = (∏' i, a i) * ∏' i, b i := by
    rw [← tprod_mul_prob ha hb]
    apply tprod_congr
    intro i
    by_cases hi : i ≤ n
    · simp [a,b,f,below,tail,hi,not_lt.mpr hi,clocks]
    · simp [a,b,f,below,tail,hi,lt_of_not_ge hi,clocks]
  have hl : labelCDF (base E n) x = (∏' i, a i) * ∏' i, d i := by
    rw [← tprod_mul_prob ha hd]
    apply tprod_congr
    intro i
    by_cases hi : i = 0
    · simp [hi,a,d,base,f,below,no_zero,clocks,Measure.prod_prod,p]
    by_cases hin : i ≤ n
    · simp [a,d,hi,hin,f,clocks,base,below]
    · simp [a,d,hi,hin,base,below,clocks]
  have hp : p = ∏' i, b i := by
    have hz : streamCDF 0 x = 1 := by
      unfold streamCDF
      rw [(band_hasProd 0 hx).tprod_eq,maxLaw_Iic _ hx]
      simp
    rw [show p = labelCDF (tail E n) x * streamCDF 0 x from maximum_Iic (tail_bound h n) hx,
      hz,mul_one]
    rfl
  have hd' : (∏' i, d i) = p := by
    rw [tprod_eq_prod (s := {0}) (fun i hi => by simp [d,show i ≠ 0 by simpa using hi])]
    simp [d]
  rw [hl,he,hd',hp]

theorem maximum_eq (h : E.valid) (n : ℕ) (hn : 1 ≤ n) :
    (approx E n).sample.map (approx E n).M = E.ordinary.sample.map E.O := by
  have hs := PS.Slots.maximum_eq (base_bound h n) (positive h) n n hn
  have hp : (n : ℝ) ≠ 0 := by positivity
  simp only [div_self hp,ENNReal.ofReal_one,one_smul] at hs
  refine hs.symm.trans ?_
  have hb := bounded_addStream (base_bound h n) (positive h)
  have := (Measure.isProbabilityMeasure_map_iff
    ((base E n).addStream E.ordinary.ν).measurable_M.aemeasurable).mpr (sample_prob hb)
  apply Measure.ext_of_Iic
  intro x
  by_cases hx : 0 ≤ x
  · rw [maximum_Iic hb hx,Normal.O,maximum_Iic (ordinary_bound h) hx]
    change labelCDF (base E n) x * streamCDF (0 + E.ordinary.ν) x = _
    rw [zero_add,label_eq h n hx]
  · exact (maximum_Iic_neg _ (lt_of_not_ge hx)).trans (maximum_Iic_neg _ (lt_of_not_ge hx)).symm

end Sharp.Prices.Approx
