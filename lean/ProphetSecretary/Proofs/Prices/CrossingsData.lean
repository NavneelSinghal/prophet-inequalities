module

public import ProphetSecretary.Proofs.Prices.MovementCut
import all ProphetSecretary.Proofs.Prices.MovementCut
public import ProphetSecretary.Proofs.Prices.ApproxFailure
public import ProphetSecretary.Proofs.Games.PercentileWaitLaw
public import ProphetSecretary.Proofs.Games.Pending

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Crossings
open Game PS Flow Movement
variable {G : Game} {A S T : Finset ℕ} {x y s t q : ℝ}

def Q (G : Game) (S : Finset ℕ) : ℝ := ∏ i ∈ S, (1-success G i)

structure Setup (G : Game) : Prop where
  unit : G.finiteUnit
  zero : G.ν = 0
  finite : G.active.Finite
  success_lt : ∀ i ∈ G.active, success G i < 1

theorem facts (h : Setup G) (hS : (S : Set ℕ) ⊆ G.active) (x : ℝ) :
    cut G S x ∈ Icc 0 1 ∧
    ∀ t ∈ Icc (0:ℝ) 1, (G.v S t < x → t ≤ cut G S x) ∧ (x ≤ G.v S t → cut G S x ≤ t) :=
  Movement.cut_facts h.unit h.zero h.success_lt hS x

theorem Q_pos (h : Setup G) (hS : (S : Set ℕ) ⊆ G.active) : 0 < Q G S :=
  Finset.prod_pos fun i hi => sub_pos.mpr (h.success_lt i (hS hi))

theorem fail_eq (h : Setup G) (hS : (S : Set ℕ) ⊆ G.active) (s : ℝ) :
    fail G S s = Q G S := by
  obtain ⟨B,hB⟩ := h.unit.1.1
  simp only [fail,h.zero,show (0 : Law).real univ = 0 by simp,
    mul_zero,exp_zero,one_mul]
  refine (S.tprod_subtype (fun i => (G.law i).real {0})).trans ?_
  exact Finset.prod_congr rfl fun i hi => Approx.atom_zero (hB.2.2.1 i (hS hi)).1

theorem v_strict (h : Setup G) (hS : (S : Set ℕ) ⊆ G.active) :
    StrictMonoOn (G.v S) (Icc 0 1) := by
  intro t ht u hu htu
  exact sub_pos.mp ((mul_pos (duration_mem h.success_lt hS).1 (sub_pos.mpr htu)).trans_le
    (slope_closed h.unit h.zero hS ht ⟨htu.le,hu.2⟩))

theorem mono (h : Setup G) (hS : (S : Set ℕ) ⊆ G.active) :
    Monotone (cut G S) := by
  intro x y hxy
  by_contra! hlt
  obtain ⟨r,hr,hr'⟩ := exists_between hlt
  have hr₀ : r ∈ Icc (0:ℝ) 1 :=
    ⟨(facts h hS y).1.1.trans hr.le,hr'.le.trans (facts h hS x).1.2⟩
  have ha := ((facts h hS y).2 r hr₀).1
  have hb := ((facts h hS x).2 r hr₀).2
  exact hr'.not_ge (hb (hxy.trans (le_of_not_gt (fun hl => hr.not_ge (ha hl)))))

theorem anti (h : Setup G) (hT : (T : Set ℕ) ⊆ G.active) (hST : S ⊆ T) (x : ℝ) :
    cut G T x ≤ cut G S x := by
  obtain ⟨B,hB⟩ := h.unit.1.1
  have hS : (S : Set ℕ) ⊆ G.active := fun _ hi => hT (hST hi)
  apply sub_nonpos.mp
  apply cut_gap h.unit h.zero h.success_lt hT hS le_rfl
  intro s hs t ht hs' ht'
  have ht₀ : t ∈ Icc (0:ℝ) 1 := ⟨hs.1.le.trans ht.1.le,ht.2⟩
  exact absurd (hs'.trans_lt ((v_strict h hS (Ioc_subset_Icc_self hs) ht₀ ht.1).trans_le
    (v_mono hB ht₀ (Finset.coe_subset.mpr hST)))) ht'.not_gt

theorem at_cut (h : Setup G) (hS : (S : Set ℕ) ⊆ G.active) (hx : cut G S x ∈ Ioo 0 1) :
    G.v S (cut G S x) = x := by
  obtain ⟨B,hB⟩ := h.unit.1.1
  have hv := (Cut.continuous_v hB h.unit.1.2.1 S).continuousAt
    (Icc_mem_nhds hx.1 hx.2)
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨r,⟨hr,hr'⟩,hrx⟩ :=
      ((eventually_mem_nhdsWithin.and ((eventually_gt_nhds hx.1).filter_mono
        (nhdsWithin_le_nhds (s := Iio (cut G S x))))).and
          (hv.continuousWithinAt.eventually (eventually_gt_nhds hlt))).exists
    exact (show r < cut G S x from hr).not_ge
      (((facts h hS x).2 r ⟨hr'.le,lt_trans hr hx.2 |>.le⟩).2 hrx.le)
  · by_contra! hlt
    obtain ⟨r,⟨hr,hr'⟩,hrx⟩ :=
      ((eventually_mem_nhdsWithin.and ((eventually_lt_nhds hx.2).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (cut G S x))))).and
          (hv.continuousWithinAt.eventually (eventually_lt_nhds hlt))).exists
    exact (show cut G S x < r from hr).not_ge
      (((facts h hS x).2 r ⟨(lt_trans hx.1 hr).le,hr'.le⟩).1 hrx)

end Sharp.Prices.Crossings
