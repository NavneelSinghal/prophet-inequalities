module

public import ProphetSecretary.Proofs.Games.FloorData
public import ProphetSecretary.Proofs.Games.TrialDerivative

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

open Trial
variable {i : ℕ} {ν : Law}

/-- After a label arrives, changing its distribution cannot affect the value
of any remaining set. Use the one-sided payoff comparison at full size. -/
theorem label_gain [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : G.Enlarged) (hf : F.Enlarged)
    (hJ : 0 < G.J) (hm : Integrable id μ) (hn : Integrable id ν) (hi : i ∈ G.active)
    (hs : Shift G F (i+1) μ ν 1) :
    (∫ x, G.A (i+1) x ∂μ) - (∫ x, G.A (i+1) x ∂ν) ≤ F.V - G.V := by
  have hw : F.W (i+1) = G.W (i+1) := by
    funext t w
    unfold W v
    exact equivalent_V (by simp [Game.subset,pending,without,hs.active])
      (by simp [Game.subset,hs.running]) (hf.2.1.trans h.2.1.symm)
      (by simp [Game.subset,hs.stream (Nat.succ_ne_zero i)]) (fun k hk => hs.labels k hk.2.1.2)
  have he := (quotient_bounds h hf hJ hm hn (Or.inr ⟨i,hi,rfl⟩) hs one_pos).1
  rw [div_one] at he
  rw [← delta_pay h.1.choose_spec h.2.1 (i+1) hm hn]
  simpa only [pay,hw] using he

theorem single_gain (h0 : (blank G b).Enlarged) (h1 : (single G b i).Enlarged)
    (hj : 0 < G.J) (hi : i ∈ G.active) (ho : Offer (G.law i)) :
    (single G b i).V - (blank G b).V ≤
      (G.law i).real (Iic b) * (single G b i).A (i+1) b := by
  have := ho.1
  let r := G.law i (Iic b)
  have hr : r ≠ ⊤ := measure_ne_top _ _
  have hf (x : ℝ) : IsFiniteMeasure (r • Measure.dirac x) := ⟨by
    simp [hr.lt_top]⟩
  have := hf 0
  have := hf b
  have hs : Shift (single G b i) (blank G b) (i+1)
      (r • Measure.dirac 0) (r • Measure.dirac b) 1 := by
    refine ⟨rfl,rfl,?_,fun _ => rfl,?_⟩
    · intro k hk
      exact (Function.update_of_ne (show k ≠ i by omega) _ _).symm
    · simp [Game.marks,single,change,blank,stage,reset,r,add_right_comm]
  have hg := label_gain h1 h0 hj
    ((integrable_dirac (f:=id) (by finiteness)).smul_measure hr)
    ((integrable_dirac (f:=id) (by finiteness)).smul_measure hr) hi hs
  rw [integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac,
    (Cal.A_zero h1.1.choose_spec h1.2.1 _).1,smul_zero,smul_eq_mul] at hg
  unfold r at hg
  unfold Measure.real
  linarith


theorem restore_gain {S : Set ℕ} (h0 : (stage G b S ν).Enlarged)
    (h1 : (stage G b (insert i S) ν).Enlarged)
    (hj : 0 < G.J) (hi : i ∈ G.active) (ho : Offer (G.law i)) (hn : i ∉ S) :
    (∫ x in Iic b, (stage G b S ν).A (i+1) x ∂G.law i) ≤
      (stage G b (insert i S) ν).V - (stage G b S ν).V := by
  have := ho.1
  let r := G.law i (Iic b)
  have hr : r ≠ ⊤ := measure_ne_top _ _
  have : IsFiniteMeasure (r • Measure.dirac (0:ℝ)) := ⟨by simp [hr.lt_top]⟩
  have hs : Shift (stage G b S ν) (stage G b (insert i S) ν) (i+1)
      ((G.law i).restrict (Iic b)) (r • Measure.dirac 0) 1 := by
    refine ⟨rfl,rfl,?_,fun _ => rfl,?_⟩
    · intro k hk
      simp only [stage,mem_insert_iff,show k ≠ i by omega,false_or]
    · simp only [Game.marks,stage,mem_insert,ite_true,ite_eq_right hn,reset,r,ENNReal.ofReal_one,one_smul]
      rw [add_right_comm,← compl_Ioi (a:=b),Measure.restrict_add_restrict_compl measurableSet_Ioi]
  have hg := label_gain h0 h1 hj (show Integrable id ((G.law i).restrict (Iic b)) from
    ho.2.2.integrableOn) ((integrable_dirac (f:=id) (by finiteness)).smul_measure hr) hi hs
  rwa [integral_smul_measure,integral_dirac,(Cal.A_zero h0.1.choose_spec h0.2.1 _).1,
    smul_zero,sub_zero] at hg

end Sharp.PS.Floor
