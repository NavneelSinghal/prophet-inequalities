module

public import ProphetSecretary.Proofs.Games.WindowPolicyData
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Window
open Game Windows
variable {n : ℕ} {A : Windows.System n} {G : Game} {B : ℝ} {a : Fin n ↪ ℕ}

/-! Compare the two payoffs label by label. The acceptance tests
ask whether each competitor's clock missed its window before the
given arrival. The prophet tests compare amounts with fixed priority
in ties. In both tests the label contributes its own amount. -/

def accept (A : Windows.System n) (a : Fin n ↪ ℕ) (i : Fin n) :=
  {w : Sample | 1-(w.1 (a i)).1 ≤ duration A i (w.1 (a i)).2 ∧
    w ∈ rectangle a (Finset.univ.erase i) (fun j => safe A j (1-(w.1 (a i)).1))}

def winner (a : Fin n ↪ ℕ) (i : Fin n) :=
  {w : Sample | w ∈ rectangle a (Finset.univ.erase i)
    (fun j => univ ×ˢ Key.rival i j (w.1 (a i)).2)}

def share (a : Fin n ↪ ℕ) (i : Fin n) (D : Set Sample) :=
  D.indicator (fun w => (w.1 (a i)).2)

theorem read_meas (a : Fin n ↪ ℕ) (i : Fin n) :
    Measurable (fun w : Sample => w.1 (a i)) :=
  (measurable_pi_apply _).comp measurable_fst

theorem accept_meas (ha : A.base) (a : Fin n ↪ ℕ) (i : Fin n) :
    MeasurableSet (accept A a i) := by
  let hit (j : Fin n) := fun w : Sample => 1-(w.1 (a j)).1 ≤ duration A j (w.1 (a j)).2
  have hm (j : Fin n) : Measurable (hit j) :=
    measurableSet_setOfPred.mp (measurableSet_le (measurable_const.sub (read_meas a j).fst)
      ((duration_meas ha j).comp (read_meas a j).snd))
  unfold accept
  rw [measurableSet_setOfPred]
  refine (hm i).and (Measurable.forall fun j => Measurable.imp measurable_const ?_)
  exact (hm j).imp (measurableSet_setOfPred.mp
    (measurableSet_le (measurable_const.sub (measurable_const.sub (read_meas a i).fst))
      (read_meas a j).fst))

theorem winner_meas (a : Fin n ↪ ℕ) (i : Fin n) : MeasurableSet (winner a i) := by
  unfold winner
  rw [measurableSet_setOfPred]
  refine Measurable.forall fun j => Measurable.imp measurable_const ?_
  rw [← measurableSet_setOfPred]
  simp only [mem_prod,mem_univ,true_and,Key.rival]
  split
  · exact measurableSet_lt (read_meas a j).snd (read_meas a i).snd
  · exact measurableSet_le (read_meas a j).snd (read_meas a i).snd

theorem share_meas (a : Fin n ↪ ℕ) (i : Fin n) {D : Set Sample} (hd : MeasurableSet D) :
    Measurable (share a i D) := (read_meas a i).snd.indicator hd

theorem share_int (h : G.bounded B) (hr : Clocks.Realizes G A.X a) (i : Fin n)
    {D : Set Sample} (hd : MeasurableSet D) : Integrable (share a i D) G.sample := by
  have hi : a i ∈ G.active := hr.active.symm ▸ ⟨i,rfl⟩
  exact ((mark_marginal h _ hi).integrable_comp measurable_id.aestronglyMeasurable).mpr
    (h.2.2.1 _ hi).1.2.2 |>.indicator hd

theorem winner_mean (h : G.bounded B) (hr : Clocks.Realizes G A.X a) (ha : A.base) (i : Fin n) :
    (∫ w, share a i (winner a i) w ∂G.sample) = ∫ x, chance A i x * x ∂A.X i := by
  have : ∀ i, IsProbabilityMeasure (A.X i) := fun i => (ha.2.1 i).1
  have hm := winner_meas a i
  rw [payment h hr ha i (share_meas a i hm) (share_int h hr i hm)
    (fun _ => True) (fun p j => univ ×ˢ Key.rival i j p.2)
    (fun _ _ => MeasurableSet.univ.prod (Key.measurable_rival _ _ _))
    (by
      filter_upwards with w
      by_cases hw : w ∈ winner a i
      · rw [share,indicator_of_mem hw,ite_eq_left ⟨trivial,hw⟩]
      · rw [share,indicator_of_notMem hw,ite_eq_right (fun hs => hw hs.2)])]
  simp only [ite_true,measureReal_prod_prod,probReal_univ,one_mul,integral_const,one_smul,chance]

theorem clock_integral (d x : ℝ) (hd : d ∈ Windows.unit) (f : ℝ → ℝ) :
    (∫ t, if 1-t ≤ d then f (1-t)*x else 0 ∂uniform) = (∫ s in (0:ℝ)..d, f s)*x := by
  have he := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1)
    (fun s => if s ≤ d then f s*x else 0) 1
  rw [sub_self,sub_zero,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one] at he
  refine he.trans ?_
  change (∫ s in Ioc (0:ℝ) 1, (Iic d).indicator (fun s => f s*x) s) = _
  rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ioc_inter_Iic,min_eq_right hd.2,integral_mul_const,
    intervalIntegral.integral_of_le hd.1]

theorem accept_mean (h : G.bounded B) (hr : Clocks.Realizes G A.X a) (ha : A.base)
    (ht : A.time 1 ≤ 1) (i : Fin n) :
    (∫ w, share a i (accept A a i) w ∂G.sample) =
      A.g * ∫ w, share a i (winner a i) w ∂G.sample := by
  have hm := accept_meas ha a i
  rw [payment h hr ha i (share_meas a i hm) (share_int h hr i hm)
    (fun p => 1-p.1 ≤ duration A i p.2) (fun p j => safe A j (1-p.1))
    (fun _ _ => safe_meas ha _ _) (by filter_upwards with w; simp [share,accept,indicator]),
    winner_mean h hr ha i,← integral_const_mul]
  have hw : ∀ᵐ x ∂A.X i, duration A i x = A.length i (chance A i x) := by
    have hp : MeasurePreserving (quantile (A.X i)) uniform (A.X i) :=
      ⟨Key.meas_amount A ha.2.1 i,Key.amount_law A ha.2.1 i⟩
    have hm' : Measurable (fun x => A.length i (chance A i x)) :=
      (continuousOn_iff_continuous_domRestrict.mp (ha.2.2.2.1 i).1).measurable.comp
        ((chance_meas ha i).subtype_mk (h:=chance_mem ha i))
    rw [← hp.map_eq,ae_map_iff hp.measurable.aemeasurable
      (measurableSet_eq_fun (duration_meas ha i) hm')]
    exact .of_forall (duration_eq ha ht i)
  refine integral_congr_ae ?_
  filter_upwards [hw] with x hx
  refine Eq.trans (b := ∫ t, if 1-t ≤ duration A i x then A.others i (1-t)*x else 0 ∂uniform)
    (integral_congr_ae ?_) ?_
  · filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc]
      with t ht'
    simp only [safe_prob ha ht _ (sub_nonneg.mpr ht'.2),Windows.System.others]
  rw [clock_integral _ _ (duration_mem ha i x),hx,
    (ha.2.2.2.1 i).2.2.2.2 _ (chance_mem ha i x),mul_assoc]

end Sharp.PS.Window

