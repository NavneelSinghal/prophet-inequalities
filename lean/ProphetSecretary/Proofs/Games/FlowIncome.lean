module

public import ProphetSecretary.Proofs.Games.FlowState
public import ProphetSecretary.Proofs.Games.FlowSlotGain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Flow
open ProbabilityTheory Slots


/- A background label is available on both sides. A slot on the left has
no corresponding label on the right, so we retain its gain at the right
continuation price and compare this gain with the extra stream. -/

variable {G : Game} {ν : Law} {S : State} {B s : ℝ} {m N : ℕ}

private theorem back_sum (f : ℕ → ℝ) (N : ℕ) (S : State) :
    ∑ i ∈ back N S, f i = ∑ i ∈ S, if N ≤ i then f (i-N) else 0 := by
  rw [back,Finset.sum_image,Finset.sum_filter]
  intro i hi j hj he
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  dsimp at he
  omega

private theorem back_erase (N : ℕ) (S : State) (i : ℕ) :
    back N (S.erase i) = if N ≤ i then (back N S).erase (i-N) else back N S := by
  by_cases hi : N ≤ i
  · rw [ite_eq_left hi]
    ext j
    simp only [back,Finset.mem_image,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨k,⟨⟨hk,hS⟩,hn⟩,rfl⟩
      exact ⟨by omega,k,⟨hS,hn⟩,rfl⟩
    · rintro ⟨hj,k,⟨hS,hn⟩,rfl⟩
      exact ⟨k,⟨⟨by omega,hS⟩,hn⟩,rfl⟩
  · rw [ite_eq_right hi,back,Finset.filter_erase,Finset.erase_eq_of_notMem
      (by simp [hi])]
    rfl

private theorem common {μ : Law} (hμ : Offer μ) (a b : ℝ) :
    gain μ a + a ≤ gain μ b + b + pos (a-b) := by
  let := hμ.1
  have hi (z : ℝ) : Integrable (fun y => pos (y-z)) μ :=
    (hμ.2.2.sub (integrable_const z)).sup (integrable_const (0:ℝ))
  have he (z : ℝ) (y : ℝ) : pos (y-z) + z = max y z := by
    rw [pos,← sub_self z,max_sub_sub_right,sub_add_cancel]
  have hu : (∫ y, pos (y-a) + a ∂μ) ≤ ∫ y, pos (y-b) + b + pos (a-b) ∂μ := by
    refine integral_mono ((hi a).add (integrable_const _))
      (((hi b).add (integrable_const _)).add (integrable_const _)) ?_
    intro y
    change pos (y-a) + a ≤ pos (y-b) + b + pos (a-b)
    rw [he,he]
    exact max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _)))
      ((sub_le_iff_le_add'.mp (le_max_left (a-b) 0)).trans
        (add_le_add (le_max_right _ _) le_rfl))
  have hi₂ : Integrable (fun y => pos (y-b)+b) μ := (hi b).add (integrable_const b)
  rwa [integral_add (hi a) (integrable_const _),
    integral_add hi₂ (integrable_const _),
    integral_add (hi b) (integrable_const _),integral_const,integral_const,integral_const,
    probReal_univ,one_smul,one_smul,one_smul] at hu

private def term (G : Game) (S : State) (s : ℝ) (i : ℕ) :=
  (gain (G.law i) (continuation G (S.erase i) s)
    + continuation G (S.erase i) s - continuation G S s) / s

private theorem term_le (h : regular G B) (hν : positiveMarks ν B) (hm : 1 ≤ m)
    (hS : (S : Set ℕ) ⊆ (G.slots m N ν).active) (hs : 0 < s)
    (hd : 0 ≤ difference G ν m N S s) (i : ℕ) (hi : i ∈ S) :
    term (G.slots m N ν) S s i -
      (if N ≤ i then term (right G ν m N) (back N S) s (i-N) else 0) ≤
    (deficit G ν m N (S.erase i) s - deficit G ν m N S s) / s +
      (if i < N then gain (maxLaw ((m:ℝ≥0∞)⁻¹ • ν))
        (continuation (right G ν m N) (back N S) s) / s else 0) := by
  let L := G.slots m N ν
  let R := right G ν m N
  have ho : Offer (L.law i) := ((Game.bounded_slots h.1 hν hm N).2.2.1 i (hS hi)).1
  have he : deficit G ν m N S s = difference G ν m N S s := max_eq_left hd
  rw [he,deficit,difference,back_erase,difference]
  by_cases hiN : i < N
  · rw [ite_eq_right hiN.not_ge,ite_eq_right hiN.not_ge,ite_eq_left hiN,sub_zero,← add_div]
    refine div_le_div_of_nonneg_right ?_ hs.le
    have hh := common ho (continuation L (S.erase i) s) (continuation R (back N S) s)
    have hL : L.law i = maxLaw ((m:ℝ≥0∞)⁻¹ • ν) := ite_eq_left hiN
    rw [← hL]
    dsimp only [L,R] at hh
    linarith only [hh]
  · have hin := le_of_not_gt hiN
    rw [ite_eq_left hin,ite_eq_left hin,ite_eq_right hiN,add_zero,term,term,← sub_div]
    refine div_le_div_of_nonneg_right ?_ hs.le
    have hh := common ho (continuation L (S.erase i) s)
      (continuation R ((back N S).erase (i-N)) s)
    have hL : R.law (i-N) = L.law i := (ite_eq_right hiN).symm
    rw [hL]
    dsimp only [L,R] at hh
    linarith only [hh]


private theorem mark_int (hν : positiveMarks ν B) (x : ℝ) :
    Integrable (fun y => pos (y-x)) ν := by
  have : IsFiniteMeasure ν := ⟨hν.1⟩
  refine Integrable.of_bound (((measurable_id.sub measurable_const).max
    measurable_const).aestronglyMeasurable) (pos (B-x)) ?_
  filter_upwards [hν.2] with y hy
  rw [Real.norm_of_nonneg (show 0 ≤ pos (y-x) from le_max_right _ _)]
  exact max_le_max (sub_le_sub hy.2 le_rfl) le_rfl

private theorem stream_le (h : regular G B) (hν : positiveMarks ν B) {a b : ℝ}
    (hab : b ≤ a) (m N : ℕ) :
    gain G.ν a + (N:ℝ)/m * gain ν b ≤ gain (right G ν m N).ν b := by
  have hg : gain G.ν a ≤ gain G.ν b :=
    integral_mono (mark_int h.2.2.2 a) (mark_int h.2.2.2 b)
      (fun _ => max_le_max (sub_le_sub le_rfl hab) le_rfl)
  unfold right Game.addStream gain
  rw [integral_add_measure (mark_int h.2.2.2 _) (mark_int (hν.smul ENNReal.ofReal_lt_top) _),
    integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity)]
  exact add_le_add hg le_rfl

theorem income_le (h : regular G B) (hν : positiveMarks ν B) (hm : 1 ≤ m)
    (hS : (S : Set ℕ) ⊆ (G.slots m N ν).active) (hs : s ∈ Ioo (0:ℝ) 1)
    (hd : 0 ≤ difference G ν m N S s) :
    income (G.slots m N ν) S s - income (right G ν m N) (back N S) s ≤
      drift (fun T => deficit G ν m N T s) S s + B*charge N (ν.real univ/m) S s := by
  let L := G.slots m N ν
  let R := right G ν m N
  let a := continuation L S s
  let b := continuation R (back N S) s
  let μ := maxLaw ((m:ℝ≥0∞)⁻¹ • ν)
  have hR : R.bounded B := Game.bounded_addStream h.1 (hν.smul ENNReal.ofReal_lt_top)
  have hb : 0 ≤ b := by
    have hw := Game.wait_le_V (Game.bounded_subset hR (back N S) (Ioo_subset_Icc_self hs))
    change s * G.J + G.bonus ≤ b at hw
    rw [h.2.1,add_zero] at hw
    exact (mul_nonneg hs.1.le h.1.2.1).trans hw
  have hsg : (pending N S:ℝ)/s * gain μ b ≤
      (N:ℝ)/m * gain ν b + B * charge N (ν.real univ/m) S s :=
    slot_gain hν h.1.1 hm N (pending N S) hs.1 hb
  have hg := stream_le h hν (show b ≤ a from sub_nonneg.mp hd) m N
  have ht := Finset.sum_le_sum (term_le h hν hm hS hs.1 hd)
  rw [Finset.sum_sub_distrib,← back_sum,Finset.sum_add_distrib,
    ← Finset.sum_filter (fun i => i < N) (fun _ => gain μ b / s),
    Finset.sum_const,nsmul_eq_mul] at ht
  change (∑ i ∈ S, term L S s i) - (∑ i ∈ back N S, term R (back N S) s i) ≤
    drift (fun T => deficit G ν m N T s) S s + (pending N S:ℝ)*(gain μ b/s) at ht
  rw [← mul_div_assoc,mul_div_right_comm] at ht
  change (G.J + gain G.ν a + ∑ i ∈ S, term L S s i) -
    (G.J + gain R.ν b + ∑ i ∈ back N S, term R (back N S) s i) ≤ _
  linarith only [ht,hg,hsg]

end Sharp.PS.Flow
