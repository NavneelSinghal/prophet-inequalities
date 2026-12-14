module

public import ProphetSecretary.Proofs.Fixed.LogPlanGrid
public import ProphetSecretary.Proofs.Fixed.Regular
public import ProphetSecretary.Proofs.Games.PrizeReverse
public import ProphetSecretary.Proofs.Games.Universal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed.LogPlan
open PS IID.Finite Game.Prize PS.Approximation


/- Identify the two discrete Bellman values with the finite games, then
use Lemma slots and the rare-prize comparison at the same grid time. -/

variable {μ ν : Law} {m k : ℕ} {d B s : ℝ}

def bg (d : ℝ) (S : Set ℕ) : Game := {restricted d 0 0 with active := {0} ∩ S}

theorem bg_bound (hd : d ∈ Icc 0 B) (S : Set ℕ) : (bg d S).bounded B := by
  simpa [bg,Game.subset,restricted] using
    Game.bounded_subset (Restricted.background hd) S (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)

theorem pending_slots (hd : d ∈ Icc 0 B) (hν : positiveMarks ν B) (hm : 1 ≤ m) (k : ℕ) :
    ((bg d {0}).slots m k ν).V = U (maxLaw ((m : ℝ≥0∞)⁻¹ • ν)) d k := by
  let μ := maxLaw ((m : ℝ≥0∞)⁻¹ • ν)
  have ho : Offer μ :=
    (Slots.maxLaw_offer (hν.smul (ENNReal.inv_lt_top.mpr (by positivity))) (hd.1.trans hd.2)).1
  have hr : Clocks.Realizes ((bg d {0}).slots m k ν)
      (anchored k d μ) (Restricted.labels k) := by
    constructor
    · ext i
      constructor
      · rintro (hi|⟨j,hj,rfl⟩)
        · exact ⟨(⟨i,hi⟩ : Fin k).succ,by simp [Restricted.labels]⟩
        · have : j = 0 := hj.1
          exact ⟨0,by simp [this,Restricted.labels]⟩
      · rintro ⟨j,rfl⟩
        cases j using Fin.cases with
        | zero => exact Or.inr ⟨0,⟨rfl,rfl⟩,by simp [Restricted.labels]⟩
        | succ j => exact Or.inl (by simp [Restricted.labels])
    · intro j
      cases j using Fin.cases with
      | zero => simp [Game.slots,Restricted.labels,bg,restricted,anchored]
      | succ i => simp [Game.slots,Restricted.labels,anchored,i.isLt,μ]
    · rfl
  exact (Clocks.value_eq (Game.bounded_slots (bg_bound hd _) hν hm k) hr
    rfl rfl (anchored_offers hd.1 ho)).trans (IID.Finite.secretary_eq k hd.1 ho)

theorem spent_slots (hd : d ∈ Icc 0 B) (hν : positiveMarks ν B) (hm : 1 ≤ m) (k : ℕ) :
    ((bg d ∅).slots m k ν).V = V (maxLaw ((m : ℝ≥0∞)⁻¹ • ν)) k := by
  let μ := maxLaw ((m : ℝ≥0∞)⁻¹ • ν)
  let a : Fin k ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  let X : Family k := fun _ => μ
  have ho : ∀ i, Offer (X i) := fun _ =>
    (Slots.maxLaw_offer (hν.smul (ENNReal.inv_lt_top.mpr (by positivity))) (hd.1.trans hd.2)).1
  have hr : Clocks.Realizes ((bg d ∅).slots m k ν) X a := by
    constructor
    · ext i
      constructor
      · rintro (hi|⟨j,hj,rfl⟩)
        · exact ⟨⟨i,hi⟩,rfl⟩
        · exact hj.2.elim
      · rintro ⟨j,rfl⟩
        exact Or.inl j.isLt
    · intro j
      exact ite_eq_left j.isLt
    · rfl
  rw [Clocks.value_eq (Game.bounded_slots (bg_bound hd _) hν hm k) hr rfl rfl ho,
    PS.bellman_value k X ho]
  have hv (S : Finset (Fin k)) : bellman X S = V μ S.card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rw [bellman.eq_1, Finset.sum_coe_sort _ (fun i => ∫ y, max y (bellman X (S.erase i)) ∂X i),
        Finset.sum_congr (rfl : S = S) (g := fun _ => step μ (V μ (S.card-1))) (by
          intro i hi
          rw [ih _ (Finset.erase_ssubset hi), Finset.card_erase_of_mem hi]
          rfl)]
      rw [Finset.sum_const, nsmul_eq_mul]
      cases S.card with
      | zero => simp [V]
      | succ j => simp only [Nat.succ_sub_one,V]; field_simp
  simpa using hv Finset.univ

theorem cont (hd : d ∈ Icc 0 B) (hν : positiveMarks ν B) (S : Set ℕ) :
    ContinuousOn ((restricted d ν 1).v S) (Icc 0 1) := by
  have hg := Restricted.bounded hd hν.1
    (hν.2.mono fun _ hx => ⟨hx.1.le,hx.2⟩) zero_le_one
  have hz : ν {0} = 0 := by
    have hh : ∀ᵐ y ∂ν, y ≠ 0 := hν.2.mono fun _ hx => hx.1.ne'
    simpa [ae_iff] using hh
  exact Game.continuous_price ⟨⟨B,hg⟩,rfl,hz⟩ hν.1 S

private theorem slot_error (hl : Universal.Estimate) (hd : d ∈ Icc 0 B)
    (hν : positiveMarks ν B) (S : Set ℕ) (hm : 1 ≤ m) (hk : k ≤ m) (hH : B < height m) :
    let r := (k:ℝ)/m
    let L := (bg d S).slots m k (ν + marks 1 (height m))
    |(restricted d ν 1).v S r-L.V| ≤ (B+1)/height m + budget (ν.real univ) m := by
  let H := height m
  let r := (k:ℝ)/m
  let F := bg d S
  let G := F.addStream (ENNReal.ofReal r • ν)
  let T := G.addStream (marks r H)
  let μ := ν + marks 1 H
  have hr : r ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold r; positivity,(div_le_one (by positivity : (0:ℝ) < m)).mpr (by exact_mod_cast hk)⟩
  have hp : 0 < H := (hd.1.trans hd.2).trans_lt hH
  have hf : F.bounded B := bg_bound hd S
  have hg : G.bounded B := Game.bounded_addStream hf (hν.smul ENNReal.ofReal_lt_top)
  have ht : (restricted d ν 1).subset S r = {G with J := r} := by
    simp [G,F,bg,Game.subset,restricted,Game.addStream]
  have hpr : |(restricted d ν 1).v S r-T.V| ≤ (B+1)/H := by
    rw [Game.v,ht,abs_of_nonneg (sub_nonneg.mpr (online_upper (widen hg hH.le)
      rfl rfl hr.1 hp))]
    exact sub_le_iff_le_add'.mpr (online_lower hg rfl rfl hr hH)
  have hsm : ENNReal.ofReal r • marks 1 H = marks r H := by
    rw [marks,marks,smul_smul,← ENNReal.ofReal_mul hr.1,mul_one_div]
  have he : F.addStream (ENNReal.ofReal r • μ) = T := by
    simp only [T,G,μ,Game.addStream,smul_add,hsm,add_assoc]
  have hμ : positiveMarks μ H := augmented hν hH.le 1 hp
  have hq : μ.real univ = ν.real univ + 1/H := by
    have : IsFiniteMeasure ν := ⟨hν.1⟩
    have : IsFiniteMeasure (marks 1 H) := ⟨(marks_pos 1 hp).1⟩
    unfold μ
    rw [measureReal_add_apply,marks_total zero_le_one hp]
  have hh := hl F μ H (widen hf hH.le) hμ rfl rfl m k hm hk
  rw [he,hq] at hh
  exact (abs_sub_le _ T.V _).trans (add_le_add hpr hh)


private theorem slot_limit (hl : Universal.Estimate) (hd : d ∈ Icc 0 B)
    (hν : positiveMarks ν B) (S : Set ℕ) (hs : s ∈ Icc (0:ℝ) 1) :
    Tendsto (fun m => ((bg d S).slots m (index s m) (ν + marks 1 (height m))).V)
      atTop (𝓝 ((restricted d ν 1).v S s)) := by
  have hc := (cont hd hν S s hs).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨index_lim hs.1,by
      filter_upwards [eventually_ge_atTop 1] with m hm
      exact ⟨by positivity, (div_le_one (by positivity : (0:ℝ) < m)).mpr
        (by exact_mod_cast index_le hs.2 m)⟩⟩)
  have he := (height_limit.const_div_atTop (B+1)).add (budget_limit (ν.real univ))
  rw [zero_add] at he
  have hu := hc.add he
  have hh := hc.sub he
  rw [add_zero] at hu
  rw [sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 1,height_limit.eventually (eventually_gt_atTop B)]
      with m hm hH
    exact sub_le_comm.mp (abs_le.mp (slot_error hl hd hν S hm (index_le hs.2 m) hH)).2
  · filter_upwards [eventually_ge_atTop 1,height_limit.eventually (eventually_gt_atTop B)]
      with m hm hH
    apply sub_le_iff_le_add'.mp
    rw [← neg_sub]
    exact neg_le.mp (abs_le.mp (slot_error hl hd hν S hm (index_le hs.2 m) hH)).1

theorem approx (hl : Universal.Estimate) (hd : d ∈ Icc 0 B) (hν : positiveMarks ν B) :
    Approx d ν ((restricted d ν 1).v {0}) ((restricted d ν 1).v ∅) := by
  constructor
  · intro s hs
    apply (slot_limit hl hd hν {0} hs).congr'
    filter_upwards [eventually_ge_atTop 1,height_limit.eventually (eventually_gt_atTop B)]
      with m hm hH
    exact pending_slots ⟨hd.1,hd.2.trans hH.le⟩ (augmented hν hH.le 1
      ((hd.1.trans hd.2).trans_lt hH)) hm _
  · intro s hs
    apply (slot_limit hl hd hν ∅ hs).congr'
    filter_upwards [eventually_ge_atTop 1,height_limit.eventually (eventually_gt_atTop B)]
      with m hm hH
    exact spent_slots ⟨hd.1,hd.2.trans hH.le⟩ (augmented hν hH.le 1
      ((hd.1.trans hd.2).trans_lt hH)) hm _

end Sharp.Fixed.LogPlan
