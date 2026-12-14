module

public import ProphetSecretary.Proofs.Prices.ApproxData
public import ProphetSecretary.Proofs.Prices.ApproxFailure
public import ProphetSecretary.Proofs.Games.FloorLabel
public import ProphetSecretary.Proofs.Games.FloorDummyValue
public import ProphetSecretary.Proofs.Games.ProphetLabelLaw
import Mathlib.Tactic.Linarith

/-! The retained ordinary labels give a common lower bound for both
continuation values. The difference on one side is bounded by the cut
error, and on the other by the mean of the tail maximum. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Approx
open Game PS

variable {E : Normal} {n : ℕ}

variable {G : Game} {B : ℝ} {s : ℝ}

private theorem gain_bound (h : G.bounded B) (hb : G.bonus = 0)
    (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : G.A j x ≤ x := by
  have := sample_prob h
  unfold A
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫ w, ∫ t, _ ∂uniform ∂G.sample) ≤ _
  refine (integral_mono_of_nonneg ?_ (integrable_const x) ?_).trans_eq (by simp)
  · filter_upwards with w
    exact integral_nonneg fun t => by unfold ind; split <;> simp [pos]
  · filter_upwards with w
    refine (integral_mono_of_nonneg ?_ (integrable_const x) ?_).trans_eq (by simp)
    · filter_upwards with t
      unfold ind
      split <;> simp [pos]
    · filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from
        ae_restrict_mem measurableSet_Ioc] with t ht
      have hw := W_nonneg h hb j w (Ioc_subset_Icc_self ht)
      unfold ind
      split
      · simpa only [one_mul,pos] using max_le (sub_le_self x hw) hx
      · simpa using hx

private theorem drop_gain (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (hz : G.ν {0} = 0) (ho : Offer (G.law 0)) (hu : ∀ᵐ x ∂G.law 0, x ≤ B) :
    G.V ≤ (G.without 1).V + (1 - (G.law 0).real {0}) * B := by
  have := ho.1
  by_cases ha : 0 ∈ G.active
  · let D := G.change 0 (Measure.dirac 0)
    have hd : D.bounded B := Prophet.bounded_change h _
      ⟨inferInstance,by simp,integrable_dirac (by simp)⟩ (by simpa using h.1)
    have he : Trial.Shift G D 1 (Measure.dirac 0) (G.law 0) 1 := by
      refine ⟨rfl,rfl,?_,fun _ => rfl,?_⟩
      · exact fun i hi => Function.update_of_ne (show i ≠ 0 by omega) _ _
      · simp [Game.marks,D,change,add_comm]
    have hv := Floor.label_gain ⟨⟨B,h⟩,hb,hz⟩ ⟨⟨B,hd⟩,hb,hz⟩ hJ
      (integrable_dirac (f:=id) (by simp)) ho.2.2 ha he
    have hdv : D.V = (G.without 1).V := by
      rw [Floor.Dummy.V_eq (i:=0) hd hb hJ (by simp [D,change])]
      exact Trial.equivalent_V rfl rfl rfl rfl fun i hi =>
        Function.update_of_ne (show i ≠ 0 from fun e => hi.2 (congrArg Nat.succ e)) _ _
    rw [integral_dirac,(Cal.A_zero h hb _).1,hdv] at hv
    have hi : (∫ x, G.A 1 x ∂G.law 0) ≤ (1 - (G.law 0).real {0}) * B := by
      have heq : (∫ x, (Ioi (0:ℝ)).indicator (fun _ => B) x ∂G.law 0) =
          (1 - (G.law 0).real {0}) * B := by
        rw [integral_indicator_const _ measurableSet_Ioi,smul_eq_mul,atom_zero ho,
          sub_sub_cancel]
      rw [← heq]
      refine integral_mono_of_nonneg ?_ ((integrable_const B).indicator measurableSet_Ioi) ?_
      · filter_upwards with x
        simp only [Game.A,intervalIntegral.integral_of_le zero_le_one]
        exact integral_nonneg fun w => integral_nonneg fun t => by unfold ind; split <;> simp [pos]
      · filter_upwards [ho.2.1,hu] with x hx hxb
        rcases hx.eq_or_lt with rfl|hp
        · rw [indicator_of_notMem self_notMem_Ioi,(Cal.A_zero h hb _).1]
        · rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from hp)]
          exact (gain_bound h hb _ hx).trans hxb
    linarith
  · have he : G.without 1 = G := by
      have he : {i ∈ G.active | i+1 ≠ 1} = G.active := by
        ext i
        exact ⟨fun h => h.1,fun hi => ⟨hi,fun hh => ha (Nat.succ.inj hh ▸ hi)⟩⟩
      simp only [without,he]
    rw [he,atom_zero ho,sub_sub_cancel]
    exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg h.1)

def stage (E : Normal) (n : ℕ) := (base E n).addStream E.ordinary.ν

theorem stage_bound (h : E.valid) (n : ℕ) : (stage E n).bounded E.G.V :=
  bounded_addStream (base_bound h n) (positive h)

theorem stage_stream (E : Normal) (n : ℕ) : (stage E n).ν = E.ordinary.ν := zero_add _

theorem stage_subset (E : Normal) (n : ℕ) (s : ℝ) (w : Sample) :
    (stage E n).subset ((base E n).pending w (1-s)) s =
    ((base E n).subset ((base E n).pending w (1-s)) s).addStream
      (ENNReal.ofReal s • E.ordinary.ν) := by
  simp [stage,Game.subset,addStream,base]

private theorem common_value (E : Normal) (n : ℕ) (s : ℝ) (w : Sample) :
    (((stage E n).subset ((base E n).pending w (1-s)) s).without 1).V =
      E.ordinary.v (E.ordinary.pending w (1-s) ∩ Iic n) s := by
  refine Trial.equivalent_V ?_ rfl rfl ?_ ?_
  · ext i
    by_cases hi : i = 0
    · simp [Game.subset,Game.pending,without,stage,base,addStream,hi,no_zero]
    · simp [Game.subset,Game.pending,without,stage,base,addStream,hi,and_assoc,and_comm,and_left_comm]
  · simp [without,Game.subset,stage_stream]
  · intro i hi
    have hne : i ≠ 0 := by rintro rfl; exact no_zero E hi.1
    exact Function.update_of_ne hne _ _

theorem price_tail (h : E.valid) (n : ℕ) (hs : s ∈ Ioc 0 1) (w : Sample) :
    |Prices.price (stage E n) s w - Prices.price E.ordinary s w| ≤
      Cut.error E.ordinary n + (1 - ((tail E n).sample.map (tail E n).M).real {0}) * E.G.V := by
  let S := E.ordinary.pending w (1-s)
  let T := (base E n).pending w (1-s)
  let F := (stage E n).subset T s
  have hc := Ioc_subset_Icc_self hs
  have ho := ordinary_bound h
  have hb : E.ordinary.bonus = 0 := h.1.1.2.1
  have hf : F.bounded E.G.V := bounded_subset (stage_bound h n) T hc
  have hj : 0 < F.J := mul_pos hs.1 (show 0 < E.G.J from h.2.1.symm ▸ zero_lt_one)
  have hz : F.ν {0} = 0 := by
    simp [F,Game.subset,stage_stream,show E.ordinary.ν {0} = 0 from h.1.1.2.2]
  have hl : F.law 0 = (tail E n).sample.map (tail E n).M := by
    simp [F,Game.subset,stage,base,addStream]
  have ht := tail_offer h n
  have hg := drop_gain hf hb hj hz (hl.symm ▸ ht.1) (hl.symm ▸ ht.2)
  rw [hl] at hg
  have hcommon : (F.without 1).V = E.ordinary.v (S ∩ Iic n) s := common_value E n s w
  have hupper := v_mono ho hc (show S ∩ Iic n ⊆ S from inter_subset_left)
  have hlow : (Cut.cut E.ordinary n).v S s ≤ E.ordinary.v (S ∩ Iic n) s := by
    have he : (Cut.cut E.ordinary n).v S s = (Cut.cut E.ordinary n).v (S ∩ Iic n) s := by
      have ha : (Cut.cut E.ordinary n).active ∩ S =
          (Cut.cut E.ordinary n).active ∩ (S ∩ Iic n) :=
        Set.ext fun _ => ⟨fun hi => ⟨hi.1,hi.2,mem_Iic.mpr (mem_Iio.mp hi.1.2).le⟩,fun hi => ⟨hi.1,hi.2.1⟩⟩
      simp only [Game.v,Game.subset,ha]
    rw [he]
    exact (Cut.v_estimate ho hb _ hc n).1
  have hle : (F.without 1).V ≤ F.V :=
    V_active_mono (S := (F.without 1).active) hf (fun _ hi => hi.1)
  have herr : 0 ≤ Cut.error E.ordinary n :=
    add_nonneg (Cut.cutoff_pos n).le (integral_nonneg (Cut.tail_nonneg _ _))
  have h0 := ht.1.1
  have hpos : 0 ≤ (1 - ((tail E n).sample.map (tail E n).M).real {0}) * E.G.V :=
    mul_nonneg (sub_nonneg.mpr ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)) ho.1
  change |F.V - E.ordinary.v S s| ≤ _
  rw [abs_sub_le_iff]
  constructor <;> linarith only [hcommon,hupper,hlow,hg,hle,herr,hpos,(Cut.v_estimate ho hb S hc n).2]

end Sharp.Prices.Approx
