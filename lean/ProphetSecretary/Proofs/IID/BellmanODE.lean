module

public import ProphetSecretary.Companion
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith

/-! The two scalar Bellman equations can be solved successively.
For existence, replace the current value by its positive part in each
arrival gain. The resulting field is bounded on the full time interval,
and all solutions starting at zero are nonnegative. For uniqueness the
original field is already globally Lipschitz in the current value. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.IID.Ranked
variable (I : Ranked)

namespace BellmanODE

local instance finiteRanks : IsFiniteMeasure I.ranks := by unfold ranks; infer_instance

abbrev T := Icc (0:ℝ) 1

def gain (s v : ℝ) := ∫ z, pos (s*I.x z - v) ∂I.ranks

lemma gain_int (s v : ℝ) : Integrable (fun z => pos (s*I.x z - v)) I.ranks :=
  (((show Integrable I.x I.ranks from I.finite).const_mul s).sub (integrable_const v)).pos_part

lemma gain_nn (s v : ℝ) : 0 ≤ gain I s v := integral_nonneg fun _ => le_max_right _ _

lemma gain_mono (s : ℝ) : Antitone (gain I s) := fun _ _ h =>
  integral_mono (gain_int I _ _) (gain_int I _ _)
    (fun _ => max_le_max (sub_le_sub_left h _) le_rfl)

def mass : NNReal := ⟨I.ranks.real univ,measureReal_nonneg⟩

lemma gain_lip (s : ℝ) : LipschitzWith (mass I) (gain I s) := by
  apply LipschitzWith.of_le_add_mul
  intro v w
  have H := integral_mono (gain_int I s v) ((gain_int I s w).add (integrable_const (dist v w)))
    (by
      intro z
      dsimp [pos]
      apply max_le
      · have hd : w-v ≤ dist v w := by rw [Real.dist_eq,abs_sub_comm]; exact le_abs_self _
        linarith [le_max_left (s*I.x z - w) (0:ℝ)]
      · exact add_nonneg (le_max_right _ _) dist_nonneg)
  simp only [Pi.add_apply] at H
  rw [integral_add (gain_int I s w) (integrable_const _),integral_const,smul_eq_mul] at H
  exact H

lemma gain_time (v : ℝ) : Continuous (fun s => gain I s v) := by
  have hx : Integrable I.x I.ranks := I.finite
  let L : NNReal := ⟨∫ z, |I.x z| ∂I.ranks, integral_nonneg (fun _ => abs_nonneg _)⟩
  apply (LipschitzWith.of_le_add_mul L _).continuous
  intro s t
  have H := integral_mono (gain_int I s v) ((gain_int I t v).add (hx.abs.mul_const (dist s t)))
    (by
      intro z
      dsimp [pos]
      apply max_le
      · have hd : I.x z * (s-t) ≤ |I.x z| * dist s t := by
          rw [Real.dist_eq,← abs_mul]
          exact le_abs_self _
        linarith [le_max_left (t*I.x z - v) (0:ℝ)]
      · exact add_nonneg (le_max_right _ _) (mul_nonneg (abs_nonneg _) dist_nonneg))
  simp only [Pi.add_apply] at H
  rw [integral_add (gain_int I t v) (hx.abs.mul_const _),integral_mul_const] at H
  exact H

variable {a c v w : ℝ → ℝ}

lemma solution (ha : ContinuousOn a T) (hc : ContinuousOn c T)
    (hn : ∀ s ∈ T, 0 ≤ c s) :
    ∃ v : ℝ → ℝ, v 0 = 0 ∧ ∀ s ∈ T,
      HasDerivWithinAt v (gain I (a s) (v s) + c s) T s := by
  let F (s y : ℝ) := gain I (a s) (pos y) + c s
  have hf (s) (hs : s ∈ T) (y) : 0 ≤ F s y := add_nonneg (gain_nn _ _ _) (hn _ hs)
  have ht (y) : ContinuousOn (fun s => F s y) T :=
    ((gain_time I (pos y)).comp_continuousOn ha).add hc
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (ht 0)
  let L : NNReal := ⟨|B|,abs_nonneg _⟩
  have hlip : LipschitzWith 1 pos :=
    (LipschitzWith.id.max (LipschitzWith.const (0:ℝ))).weaken (by simp)
  have H : IsPicardLindelof F (⟨0,left_mem_Icc.mpr zero_le_one⟩ : T) 0 L 0 L (mass I) := by
    constructor
    · intro s _
      apply LipschitzOnWith.of_le_add_mul
      intro v _ w _
      have h := ((gain_lip I (a s)).comp hlip).dist_le_mul v w
      rw [mul_one,Real.dist_eq] at h
      dsimp [F] at *
      linarith [le_abs_self (gain I (a s) (pos v) - gain I (a s) (pos w))]
    · exact fun y _ => ht y
    · intro s hs y _
      rw [Real.norm_eq_abs,abs_of_nonneg (hf s hs y)]
      have hm : F s y ≤ F s 0 := add_le_add_left
        (gain_mono I _ (show pos 0 ≤ pos y by simp [pos])) _
      exact hm.trans ((le_abs_self _).trans (((Real.norm_eq_abs _).symm.trans_le
        (hB _ hs)).trans (le_abs_self B)))
    · simp
  obtain ⟨v,h0,hv⟩ := H.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hmono : MonotoneOn v T := by
    have hd (s) (hs : s ∈ interior T) : HasDerivAt v (F s (v s)) s :=
      (hv s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)
    exact monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (hv s hs).continuousWithinAt)
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hf _ (interior_subset hs) _).trans_eq (hd s hs).deriv.symm)
  refine ⟨v,h0,fun s hs => (hv _ hs).congr_deriv ?_⟩
  have hv0 : 0 ≤ v s := h0.ge.trans (hmono (left_mem_Icc.mpr zero_le_one) hs hs.1)
  unfold F
  rw [pos,max_eq_left hv0]

lemma uniq (a c : ℝ → ℝ) (he : v 0 = w 0)
    (hv : ∀ s ∈ T, HasDerivWithinAt v (gain I (a s) (v s) + c s) T s)
    (hw : ∀ s ∈ T, HasDerivWithinAt w (gain I (a s) (w s) + c s) T s) : EqOn v w T := by
  have hm (s) (hs : s ∈ Ico (0:ℝ) 1) : T ∈ 𝓝[≥] s :=
    mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc hs.1 le_rfl)
  refine ODE_solution_unique_of_mem_Icc_right
    (v := fun s y => gain I (a s) y + c s) (K := mass I) (s := fun _ => univ)
    ?_ (fun _ hs => (hv _ hs).continuousWithinAt)
    (fun _ hs => (hv _ (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (hm _ hs))
    (fun _ _ => mem_univ _) (fun _ hs => (hw _ hs).continuousWithinAt)
    (fun _ hs => (hw _ (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (hm _ hs))
    (fun _ _ => mem_univ _) he
  intro s _
  apply LipschitzOnWith.of_dist_le_mul
  intro x _ y _
  rw [dist_add_right]
  exact (gain_lip I (a s)).dist_le_mul _ _

end BellmanODE

open BellmanODE

theorem eqs : ∃ v w, I.equations v w := by
  obtain ⟨v,h0,hv⟩ := solution I (a := fun _ => 1) (c := fun _ => 0)
    continuousOn_const continuousOn_const (fun _ _ => le_rfl)
  have hc : ContinuousOn v T := fun s hs => (hv s hs).continuousWithinAt
  obtain ⟨w,hw0,hw⟩ := solution I (a := id) (c := fun s => max I.d (v s))
    continuousOn_id (continuousOn_const.sup hc) (fun _ _ => I.hd.trans (le_max_left _ _))
  refine ⟨v,w,h0,hw0,fun s hs => ⟨?_,hw s hs⟩⟩
  simpa only [gain,one_mul,add_zero] using hv s hs

theorem unique {v w v' w' : ℝ → ℝ} (h : I.equations v w) (h' : I.equations v' w') :
    EqOn v v' (Icc 0 1) ∧ EqOn w w' (Icc 0 1) := by
  have he : EqOn v v' T := uniq I (fun _ => 1) (fun _ => 0) (h.1.trans h'.1.symm)
    (fun s hs => by simpa only [gain,one_mul,add_zero] using (h.2.2 s hs).1)
    (fun s hs => by simpa only [gain,one_mul,add_zero] using (h'.2.2 s hs).1)
  exact ⟨he,uniq I id (fun s => max I.d (v s)) (h.2.1.trans h'.2.1.symm)
    (fun s hs => (h.2.2 s hs).2) (fun s hs => by rw [he hs]; exact (h'.2.2 s hs).2)⟩

theorem at_zero {v w : ℝ → ℝ} (h : I.equations v w) :
    Tendsto (fun s => w s / s) (𝓝[>] 0) (𝓝 I.d) := by
  have H := (h.2.2 0 (left_mem_Icc.mpr zero_le_one)).2
  simp only [h.1,h.2.1,zero_mul,sub_zero,pos,max_self,integral_zero,zero_add,max_eq_left I.hd] at H
  have H' := H.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
  have he : (Ici (0:ℝ) \ {0}) = Ioi 0 := by ext x; simp [lt_iff_le_and_ne,ne_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope,he] at H'
  simpa only [funext (slope_def_field w 0),h.2.1,sub_zero] using H'

end Sharp.IID.Ranked

namespace Sharp.IID.Ranked

variable (I : Ranked) {v w : ℝ → ℝ}

theorem cont (h : I.equations v w) : ContinuousOn v (Icc 0 1) ∧ ContinuousOn w (Icc 0 1) :=
  ⟨fun _ ht => (h.2.2 _ ht).1.continuousWithinAt,
    fun _ ht => (h.2.2 _ ht).2.continuousWithinAt⟩

theorem nonneg (h : I.equations v w) : ∀ t ∈ Icc 0 1, 0 ≤ v t ∧ 0 ≤ w t := by
  intro t ht
  have H (f : ℝ → ℝ) (hf : f 0 = 0) (hc : ContinuousOn f (Icc 0 1))
      (hd : ∀ t ∈ Icc (0:ℝ) 1, ∃ d ≥ 0, HasDerivWithinAt f d (Icc 0 1) t) :
      0 ≤ f t := by
    have hm : MonotoneOn f (Icc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
      · intro t ht
        obtain ⟨d,_,he⟩ := hd _ (interior_subset ht)
        exact he.differentiableWithinAt.mono interior_subset
      · intro t ht
        obtain ⟨d,hn,he⟩ := hd _ (interior_subset ht)
        exact hn.trans_eq (he.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv.symm
    exact hf.ge.trans (hm (left_mem_Icc.mpr zero_le_one) ht ht.1)
  exact ⟨H v h.1 (I.cont h).1 (fun s hs =>
    ⟨_,integral_nonneg (fun _ => le_max_right _ _),(h.2.2 s hs).1⟩),
    H w h.2.1 (I.cont h).2 (fun s hs =>
    ⟨_,add_nonneg (integral_nonneg (fun _ => le_max_right _ _)) (I.hd.trans (le_max_left _ _)),
     (h.2.2 s hs).2⟩)⟩

end Sharp.IID.Ranked
