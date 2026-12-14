module

public import ProphetSecretary.Proofs.Prices.MovementSlope
import Mathlib.Tactic.Linarith

/-! Locating the two crossing times in ran.tex:553–561. We work with
positive times arbitrarily close to the cutoffs. This includes a cutoff
at zero without having to treat the zero-horizon rule separately. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Prices.Movement
open Game

variable {G : Game} {i : ℕ} {S R : Finset ℕ} {x r : ℝ}

private theorem cut_facts (h : G.finiteUnit) (hν : G.ν = 0)
    (hl : ∀ j ∈ G.active, success G j < 1) (hS : (S : Set ℕ) ⊆ G.active) (x : ℝ) :
    cut G S x ∈ Icc 0 1 ∧
    ∀ t ∈ Icc (0:ℝ) 1, (G.v S t < x → t ≤ cut G S x) ∧ (x ≤ G.v S t → cut G S x ≤ t) := by
  let f (s : ℝ) := ind (G.v S s < x)
  have h₀ (s : ℝ) : 0 ≤ f s := by unfold f ind; split <;> simp
  have h₁ (s : ℝ) : f s ≤ 1 := by unfold f ind; split <;> simp
  have ha : AntitoneOn f (Icc 0 1) := by
    intro s hs t ht hst
    have hm : G.v S s ≤ G.v S t := sub_nonneg.mp
      ((mul_nonneg (duration_mem hl hS).1.le (sub_nonneg.mpr hst)).trans
        (slope_closed h hν hS hs ⟨hst,ht.2⟩))
    by_cases hlt : G.v S t < x
    · simp [f,ind,hlt,hm.trans_lt hlt]
    · simpa only [f,ind,ite_eq_right hlt] using h₀ s
  have hint {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
      IntervalIntegrable f volume s t := by
    exact (ha.mono (show uIcc s t ⊆ Icc (0:ℝ) 1 by
      rw [uIcc_of_le hst]; exact Icc_subset_Icc hs ht)).intervalIntegrable
  have hub {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (∫ s in (0:ℝ)..t, f s) ≤ t := by
    have hh := intervalIntegral.integral_mono_on ht.1 (hint le_rfl ht.1 ht.2)
      intervalIntegrable_const (fun s _ => h₁ s)
    simpa using hh
  refine ⟨⟨intervalIntegral.integral_nonneg zero_le_one fun s _ => h₀ s,
    hub (right_mem_Icc.mpr zero_le_one)⟩,?_⟩
  intro t ht
  change (G.v S t < x → t ≤ ∫ s in (0:ℝ)..1, f s) ∧
    (x ≤ G.v S t → (∫ s in (0:ℝ)..1, f s) ≤ t)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint le_rfl ht.1 ht.2) (hint ht.1 ht.2 le_rfl)]
  constructor
  · intro hx
    refine le_add_of_le_of_nonneg ?_ (intervalIntegral.integral_nonneg ht.2 fun s _ => h₀ s)
    have hh := intervalIntegral.integral_mono_on ht.1 (intervalIntegrable_const (c := (1:ℝ)))
      (hint le_rfl ht.1 ht.2) (fun s hs =>
        (show 1 ≤ f t by simp [f,ind,hx]).trans
          (ha ⟨hs.1,hs.2.trans ht.2⟩ ht hs.2))
    simpa using hh
  · intro hx
    have hh := intervalIntegral.integral_mono_on ht.2 (hint ht.1 ht.2 le_rfl)
      (intervalIntegrable_const (c := (0:ℝ))) (fun s hs =>
        (ha ht ⟨ht.1.trans hs.1,hs.2⟩ hs.1).trans
          (show f t ≤ 0 by simp [f,ind,not_lt.mpr hx]))
    simp at hh
    exact (add_le_add (hub ht) hh).trans_eq (add_zero _)

theorem cut_gap (h : G.finiteUnit) (hν : G.ν = 0)
    (hl : ∀ j ∈ G.active, success G j < 1) (hS : (S : Set ℕ) ⊆ G.active)
    (hR : (R : Set ℕ) ⊆ G.active) (hr : 0 ≤ r)
    (hgap : ∀ s ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc s 1, x ≤ G.v R s → G.v S t < x → t-s ≤ r) :
    cut G S x - cut G R x ≤ r := by
  obtain ⟨hu,hu'⟩ := cut_facts h hν hl hS x
  obtain ⟨hv,hv'⟩ := cut_facts h hν hl hR x
  by_contra! hbad
  let δ := (cut G S x-cut G R x-r)/3
  have hd : 0 < δ := by unfold δ; linarith
  let s := cut G R x+δ
  let t := cut G S x-δ
  have hs : 0 < s := add_pos_of_nonneg_of_pos hv.1 hd
  have ht : t ≤ 1 := (sub_le_self _ hd.le).trans hu.2
  have hst : s < t := by unfold t s δ; linarith
  have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hs,hst.le.trans ht⟩
  have hvx : x ≤ G.v R s := le_of_not_gt fun hlt =>
    (not_lt.mpr ((hv' s (Ioc_subset_Icc_self hs')).1 hlt)) (lt_add_of_pos_right _ hd)
  have hux : G.v S t < x := lt_of_not_ge fun hle =>
    (not_lt.mpr ((hu' t ⟨hs.le.trans hst.le,ht⟩).2 hle)) (sub_lt_self _ hd)
  have hh := hgap s hs' t ⟨hst,ht⟩ hvx hux
  unfold t s δ at hh
  linarith only [hh,hbad]

end Sharp.Prices.Movement
