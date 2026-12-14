module

public import ProphetSecretary.Trials
public import ProphetSecretary.Proofs.Games.CutRestore
public import ProphetSecretary.Proofs.Games.TrialMeas
public import ProphetSecretary.Proofs.Games.Dilation
public import ProphetSecretary.Proofs.Games.Pending
public import ProphetSecretary.Proofs.Games.SlotsTransfer
public import ProphetSecretary.Proofs.Games.LocalFiniteness
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.Survival
open Game
variable {G : Game} {B t : ℝ}

/-! lift.tex:77–88. Use a second independent copy of the clocks to
determine which arrivals occur by t. For these, multiply the first
copy's time by t. The other clocks keep their late times. For stream
points the independent tests on the second array supply the thinning
coins, even for the entries beyond its own batch counts. -/

def compress (t : ℝ) (p : ℝ × ℝ) := if t < p.2 then p.2 else t * p.1

theorem early (ht : t ∈ Ioc 0 1) :
    uniform.restrict (Iic t) =
      ENNReal.ofReal t • uniform.map (fun x => t*x) := by
  have he := Real.smul_map_volume_mul_left ht.1.ne'
  rw [abs_of_pos ht.1] at he
  have hpre : (fun x => t*x) ⁻¹' Ioc 0 t = Ioc 0 1 := by
    ext x
    simp only [mem_preimage,mem_Ioc,mul_pos_iff_of_pos_left ht.1,mul_le_iff_le_one_right ht.1]
  have hi : Iic t ∩ Ioc 0 1 = Ioc 0 t :=
    Set.ext fun _ => ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
  have hh := congrArg (fun μ : Law => μ.restrict (Ioc 0 t)) he.symm
  rw [Measure.restrict_smul,Measure.restrict_map (by fun_prop) measurableSet_Ioc,hpre] at hh
  rw [uniform,Measure.restrict_restrict measurableSet_Iic,hi]
  exact hh

theorem compress_map (ht : t ∈ Ioc 0 1) :
    MeasurePreserving (compress t) (uniform.prod uniform) uniform := by
  have hm : Measurable (compress t) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_snd
      (measurable_const.mul measurable_fst)
  refine ⟨hm,Measure.ext fun U hU => ?_⟩
  have hpre : compress t ⁻¹' U =
      (((fun x => t*x) ⁻¹' U) ×ˢ Iic t) ∪ (univ ×ˢ (U \ Iic t)) := by
    ext p
    by_cases h : t < p.2
    · simp [compress,h,h.not_ge]
    · simp [compress,h,not_lt.mp h]
  have hd : Disjoint (((fun x => t*x) ⁻¹' U) ×ˢ Iic t) (univ ×ˢ (U \ Iic t)) :=
    disjoint_left.mpr fun _ h h' => h'.2.2 h.2
  have hh := congrArg (fun μ : Law => μ U) (early ht)
  rw [Measure.restrict_apply hU,smul_apply,smul_eq_mul,Measure.map_apply
    (by fun_prop) hU] at hh
  have he : uniform (Iic t) = ENNReal.ofReal t := by
    simpa [Measure.restrict_apply_univ] using
      congrArg (fun μ : Law => μ univ) (early ht)
  rw [Measure.map_apply hm hU,hpre,measure_union hd (MeasurableSet.univ.prod
    (hU.diff measurableSet_Iic)),Measure.prod_prod,Measure.prod_prod,measure_univ,
    one_mul,he,mul_comm,← hh,measure_inter_add_sdiff U measurableSet_Iic]

abbrev Pair := ℝ × ℝ

def clock (t : ℝ) (q : Pair × Pair) : Pair :=
  (compress t (q.1.1,q.2.1),q.1.2)

def batch (t : ℝ) (q : Batch × Batch) : Batch :=
  (q.1.1,fun j => clock t (q.1.2 j,q.2.2 j))

def path (t : ℝ) (p : Sample × Sample) : Sample :=
  (fun i => clock t (p.1.1 i,p.2.1 i),fun k => batch t (p.1.2 k,p.2.2 k))

theorem clock_map (ht : t ∈ Ioc 0 1) (μ : Law) [IsProbabilityMeasure μ] :
    MeasurePreserving (clock t) ((uniform.prod μ).prod (uniform.prod μ)) (uniform.prod μ) :=
  ((compress_map ht).prod (measurePreserving_fst (μ := μ) (ν := μ))).comp
    (Cut.regroup uniform μ uniform μ)

theorem path_map (h : G.bounded B) (ht : t ∈ Ioc 0 1) :
    MeasurePreserving (path t) (G.sample.prod G.sample) G.sample := by
  have := clocks_prob h
  have := batches_prob h
  have hlabel (i : ℕ) : MeasurePreserving (clock t)
      ((G.clocks i).prod (G.clocks i)) (G.clocks i) := by
    unfold clocks
    split_ifs with hi
    · have := (h.2.2.1 i hi).1.1
      exact clock_map ht _
    · exact clock_map ht _
  have hbatch (k : ℕ) : MeasurePreserving (batch t)
      ((G.batches k).prod (G.batches k)) (G.batches k) := by
    have := band_finite h k
    let ν := G.ν.restrict (band k)
    let μ := ProbabilityTheory.poissonMeasure (ν univ).toNNReal
    let ρ := fun _ : ℕ => uniform.prod (normalize ν)
    let M := Measure.infinitePi ρ
    have ha := Cut.pair_map (μ := ρ) (ν := ρ) (ρ := ρ) (fun _ => clock_map ht (normalize ν))
    exact ((measurePreserving_fst (μ := μ) (ν := μ)).prod ha).comp
      (Cut.regroup μ M μ M)
  let L := Measure.infinitePi G.clocks
  let C := Measure.infinitePi G.batches
  exact ((Cut.pair_map hlabel).prod (Cut.pair_map hbatch)).comp (Cut.regroup L C L C)

end Sharp.PS.Survival
