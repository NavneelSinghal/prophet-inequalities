module

public import ProphetSecretary.Proofs.Games.SlotsMaximum
public import ProphetSecretary.FixedOffer
import Mathlib.Tactic.Linarith

/-! No-hit probabilities for ordinary labels and the independent stream,
including the product with one label omitted in ps/fix.tex. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Sharp.PS.Slots
open scoped Classical ENNReal Sharp.Cloud

namespace Sharp

namespace Game

variable {G : Game} {B : ℝ}

theorem labelCDF_real (h : G.bounded B) (x : ℝ) :
    (labelCDF G x).toReal = ∏' i : G.active, (1 - (G.law i).real (Ioi x)) := by
  let f (i : ℕ) := G.clocks i (below G x i)
  have := clocks_prob h
  have hf (i : ℕ) : f i ≤ 1 := prob_le_one
  have ht := (ENNReal.tendsto_toReal ((tprod_le_one hf).trans_lt ENNReal.one_lt_top).ne).comp
    (ENNReal.multipliable_of_le_one hf).hasProd
  have hp : HasProd (fun i => (f i).toReal) (labelCDF G x).toReal := by
    simpa only [Function.comp_def, ENNReal.toReal_prod] using! ht
  rw [← hp.tprod_eq,tprod_subtype G.active (fun i => 1 - (G.law i).real (Ioi x))]
  apply tprod_congr
  intro i
  by_cases hi : i ∈ G.active
  · have := (h.2.2.1 i hi).1.1
    rw [Set.mulIndicator_of_mem hi]
    simp only [f,clocks,below,hi,ite_true,Measure.prod_prod,measure_univ,one_mul]
    rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,sub_sub_cancel]
    rfl
  · simp [f,below,hi]

theorem maximum_cdf (h : G.bounded B) [IsFiniteMeasure G.ν] {x : ℝ} (hx : 0 ≤ x) :
    prob G.sample (fun ω => G.M ω ≤ x) =
    (∏' i : G.active, (1 - (G.law i).real (Ioi x))) * exp (-G.ν.real (Ioi x)) := by
  have he := maximum_Iic h hx
  rw [Measure.map_apply G.measurable_M measurableSet_Iic,streamCDF,
    (band_hasProd G.ν hx).tprod_eq,maxLaw_Iic _ hx] at he
  change (G.sample (G.M ⁻¹' Iic x)).toReal = _
  rw [he, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le, labelCDF_real h]

end Game

namespace Normal

theorem q_eq {E : Normal} {B : ℝ} (h : E.G.bounded B) [IsFiniteMeasure E.G.ν] :
    E.q = (∏' i : E.ordinary.active, (1 - E.pᵢ i)) * exp (-E.G.ν.real (Ioi 0)) := by
  have : IsFiniteMeasure E.ordinary.ν := ‹IsFiniteMeasure E.G.ν›
  have ho : E.ordinary.bounded B := Game.bounded_without h 1
  have hq : (fun ω => E.O ω = 0) = (fun ω => E.ordinary.M ω ≤ 0) :=
    funext fun ω => propext ⟨le_of_eq,fun hh => le_antisymm hh (E.ordinary.M_nonneg ω)⟩
  rw [q,hq,Game.maximum_cdf ho le_rfl]
  rfl

end Normal


namespace Fixed.Reduction

theorem finite_label_prod {S : Set ℕ} (h : S.Finite) (f : ℕ → ℝ) :
    (∏' i : S, f i) = ∏ i ∈ h.toFinset, f i := by
  rw [tprod_subtype S f, tprod_eq_prod (s := h.toFinset) (by
    intro i hi
    exact Set.mulIndicator_of_notMem (fun his => hi (h.mem_toFinset.mpr his)) f)]
  exact Finset.prod_congr rfl fun _ hi => Set.mulIndicator_of_mem (h.mem_toFinset.mp hi) _

theorem q_without (F : Reduction) (h : F.base) (i : ℕ) (hi : i ∈ F.labels) :
    (∏' j : ↥(F.labels \ {i}), (1 - F.E.pᵢ j)) = exp (F.E.kᵢ i - F.l) := by
  obtain ⟨hu,hν,hf,_,_,_,hl,_,_,_,hp⟩ := h
  obtain ⟨B,hB⟩ := hu.1.1
  have : IsFiniteMeasure F.E.G.ν := by rw [hν]; infer_instance
  have hq : F.E.q = ∏' j : F.labels, (1 - F.E.pᵢ j) := by
    rw [Normal.q_eq hB,hν]
    simp [labels]
  have hfl : F.labels.Finite := hf.subset (fun _ hj => hj.1)
  have hfd : (F.labels \ {i}).Finite := hfl.sdiff
  let f := fun j => 1 - F.E.pᵢ j
  have hpi : 0 < f i := sub_pos.mpr (hp i hi).1.2
  have hqp : 0 < F.E.q := by
    rw [hq,finite_label_prod hfl f]
    exact Finset.prod_pos fun j hj => sub_pos.mpr (hp j (hfl.mem_toFinset.mp hj)).1.2
  have hed : hfd.toFinset = hfl.toFinset.erase i := by
    ext j
    simp [and_comm]
  change (∏' j : ↥(F.labels \ {i}), f j) = exp (-log (f i) - -log F.E.q)
  rw [finite_label_prod hfd f,hed, sub_neg_eq_add,exp_add,exp_neg,exp_log hpi,exp_log hqp,
    hq,finite_label_prod hfl f,← Finset.prod_erase_mul _ _ (hfl.mem_toFinset.mpr hi)]
  rw [mul_comm _ (f i), inv_mul_cancel_left₀ hpi.ne']

end Fixed.Reduction


end Sharp
