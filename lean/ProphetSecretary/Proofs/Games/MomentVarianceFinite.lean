module

public import ProphetSecretary.Proofs.Games.MomentVarianceRate
public import ProphetSecretary.Proofs.Games.MomentCharge
public import ProphetSecretary.Proofs.Games.MomentLabelPart
import all ProphetSecretary.Proofs.Games.TrialFee
public import ProphetSecretary.Proofs.Games.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud Topology
namespace Sharp.PS.Moment
open Trial Flow
open scoped Classical
variable {A S : State} {s : ℝ} {j : ℕ}
variable {G : Game} {E : Normal} {B h u v : ℝ} {μ : Law}

/-! Add the label trial costs to the squared shortfall. After
integration over the first arrival all label terms cancel. The
remaining inequality compares with the unpaid stream costs, with
their sign reversed. -/

theorem fee_le (hg : regular G B) {g : ℝ → ℝ} {K : ℝ} (hk : ∀ v ≥ 0, |g v| ≤ K)
    (T : State) (s : ℝ) (hs : s ∈ Icc 0 1) : |fee G g T s| ≤ K := by
  rw [fee_at _ _ _ hs]
  apply hk
  have he := Game.wait_le_V (Game.bounded_subset hg.1 T hs)
  rw [show (G.subset T s).bonus = 0 from hg.2.1,add_zero] at he
  exact (mul_nonneg hs.1 hg.1.2.1).trans he

theorem stream_cont (hg : regular G B) (hh : 0 ≤ h) (n : ℕ) :
    Continuous (streamFee G h n) :=
  Continuous.add (show Continuous (fun v => 2 * pos (h-v)) by unfold pos;fun_prop)
    (charge_cont hg hh n (mem_insert _ _))

theorem stream_bound (hg : regular G B) (hh : 0 ≤ h) (n : ℕ) (v : ℝ) (hv : 0 ≤ v) :
    |streamFee G h n v| ≤ 2*h + 2*h^2*(G.marks 0).real univ := by
  have hu : 0 ≤ pos (h-v) := le_max_right _ _
  refine (abs_add_le _ _).trans (add_le_add ?_ (charge_bound hg hh n (mem_insert _ _) v hv))
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ hv) hh) (by norm_num)

theorem stream_part (hg : regular G B) (hh : 0 ≤ h) (n : ℕ) :
    part G 0 (streamFee G h n) = 2*G.A 0 h + part G 0 (charge G h n 0) := by
  have he := pay_sub hg.1 hg.1 hg.2.1 hg.1 hg.2.1 0 (stream_cont hg hh n)
    (charge_cont hg hh n (mem_insert _ _))
    (stream_bound hg hh n) (charge_bound hg hh n (mem_insert _ _))
  apply sub_eq_iff_eq_add.mp
  refine he.symm.trans ?_
  rw [← part_pos,← part_const_mul]
  simp only [part,streamFee,add_sub_cancel_right]

def combined (G : Game) (h : ℝ) (n : ℕ) (A : State) :=
  potentialV G h + ∑ i ∈ A, Restore.label G i (fee G (charge G h n (i+1)))

theorem combined_step (hg : regular G B) (hJ : G.J = 1) (hh : 0 ≤ h) (n : ℕ)
    (hA : ↑A ⊆ G.active) (hS : S ⊆ A) (hs : s ∈ Ioc 0 1) :
    Restore.Bound G (price G 0) (combined G h n A) S s
      (sourceTerm G (-(fee G (streamFee G h n))) S s) := by
  have hf : ↑S ⊆ G.active := fun _ hi => hA (hS hi)
  have hi (i : ℕ) (hi : i ∈ A) : i+1 ∈ G.indices := Or.inr ⟨i,hA hi,rfl⟩
  have hp := fun T => (continuous_price hg 0 T).measurable
  let g := fun i => fee G (charge G h n (i+1))
  have hc (i : ℕ) (him : i ∈ A) (T : State) : Continuous (g i T) :=
    continuous_fee hg (charge_cont hg hh n (hi i him)) T
  have hw : Restore.Bound G (price G 0) (potentialV G h) S s
      (sourceTerm G (-(fee G (streamFee G h n))) S s -
        ∑ i ∈ S, Restore.due G i (g i) S s) :=
    Restore.rate_bound hg hf hs hp (continuous_fee hg (stream_cont hg hh n) S).neg.continuousOn
      (fun i him => (hc i (hS him) _).continuousOn)
      (potentialV_cont hg h) (fun he => by rw [he];exact potentialV_zero hg hh)
      (fun _ ht => flow_deriv hg hf ht) (fun _ ht => rate hg hJ hh n hf ht)
  have hl := Restore.Bound.sum (R:=G) (p:=price G 0) (S:=S) (s:=s)
    A (fun i => Restore.label G i (g i)) (fun i => Restore.due G i (g i) S s)
    (fun i him => Restore.label_bound hg hf hs (fun T => (hc i him T).measurable)
      (fee_le hg (charge_bound hg hh n (hi i him))))
  have he : (∑ i ∈ S, Restore.due G i (g i) S s) = ∑ i ∈ A, Restore.due G i (g i) S s :=
    Finset.sum_subset hS fun i _ hin => by simp [Restore.due,hin]
  have hw' := hw.add hl
  rw [he,sub_add_cancel] at hw'
  exact hw'


theorem combined_compare (hg : regular G B) (hJ : G.J = 1) (hh : 0 ≤ h) (n : ℕ)
    (hA : ↑A ⊆ G.active) :
    combined G h n A A 1 ≤ value G (price G 0) (-(fee G (streamFee G h n))) A 1 := by
  let L := h^2 + ∑ i ∈ A, 2*h^2*(G.marks (i+1)).real univ
  let K := max L (2*h + 2*h^2*(G.marks 0).real univ)
  refine Trial.compare (K:=K) (p:=price G 0) (f:=-(fee G (streamFee G h n))) hg hA ?_ ?_ 1
    ⟨zero_lt_one,le_rfl⟩
  · intro S hS s hs
    have hw := combined_step hg hJ hh n hA hS hs
    refine ⟨hw.1,le_trans ?_ (le_max_left _ _),hw.2.trans_eq (Restore.step_zero _ _ _ _ _ _).symm⟩
    simp only [combined,L,Pi.add_apply,Finset.sum_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)))
    · have he := saved_mem hh (vpos hg S hs)
      unfold saved at he
      rw [potentialV,potential,abs_sub_comm,abs_of_nonneg he.1]
      exact he.2
    intro i hi
    have hj : i+1 ∈ G.indices := Or.inr ⟨i,hA hi,rfl⟩
    exact Restore.label_le hg hs (by positivity) (fee_le hg (charge_bound hg hh n hj))
  intro S hS s hs
  have hk (T : State) (t : ℝ) (ht : t ∈ Icc 0 1) :
      |(-(fee G (streamFee G h n))) T t| ≤ 2*h + 2*h^2*(G.marks 0).real univ := by
    simpa only [Pi.neg_apply,abs_neg] using fee_le hg (stream_bound hg hh n) T t ht
  have hv := step_eq hg (S:=S) (f:=-(fee G (streamFee G h n))) (fun _ hi => hA (hS hi)) hs
    (fun T => (continuous_price hg 0 T).measurable)
    (fun T => (continuous_fee hg (stream_cont hg hh n) T).neg.measurable) hk
  exact ⟨hv.1,hv.2.1.trans (le_max_right _ _),hv.2.2.ge⟩

theorem finite_variance : FiniteIneq := by
  intro G B h hg hJ A hA hh n
  have hw := combined_compare hg hJ hh n hA.subset
  have hl (i : ℕ) (hi : i ∈ A) :
      Restore.label G i (fee G (charge G h n (i+1))) A 1 =
        part G (i+1) (charge G h n (i+1)) := by
    rw [Restore.label,ite_eq_left hi,div_one]
    have hj : i+1 ∈ G.indices := Or.inr ⟨i,hA.subset hi,rfl⟩
    apply value_eq_pay hg hg hg rfl rfl _ (charge_cont hg hh n hj)
    ext j
    simp [Game.without,← hA,and_comm]
  have h0 : ↑A = (G.without 0).active := by simp [Game.without,hA]
  have hv : value G (price G 0) (-(fee G (streamFee G h n))) A 1 =
      -(2 * G.A 0 h + part G 0 (charge G h n 0)) := by
    rw [← stream_part hg hh n,← neg_one_mul (part G 0 (streamFee G h n)),← part_const_mul]
    simp only [neg_one_mul]
    exact value_eq_pay hg hg hg rfl rfl h0 (stream_cont hg hh n).neg
  simp only [combined,Pi.add_apply,Finset.sum_apply,Finset.sum_congr rfl hl,hv,
    potentialV,potential] at hw
  linarith only [hw,sq_nonneg (pos (h-continuation G A 1))]

end Sharp.PS.Moment

