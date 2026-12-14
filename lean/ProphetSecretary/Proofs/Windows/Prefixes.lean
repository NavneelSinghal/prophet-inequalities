module

public import ProphetSecretary.Proofs.Windows.Edge
public import Mathlib.Data.Fin.Tuple.Sort

/-! Prefix products and summation by parts in win.tex:427–459.
We only take logarithms of prefixes with strictly positive weights. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Profile

variable {n : ℕ}

lemma abel (s : Finset (Fin n)) (w d : Fin n → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : Antitone w)
    (hp : ∀ i ∈ s, 0 < w i → ∑ j ∈ s.filter (· ≤ i), d j ≤ 0) :
    ∑ i ∈ s, w i * d i ≤ 0 := by
  induction s using Finset.induction_on_max generalizing w with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun ha => (hlt a ha).false
    have h0 := hw a (Finset.mem_insert_self _ _)
    have h1 : w a * ∑ i ∈ insert a s, d i ≤ 0 := by
      rcases h0.eq_or_lt with h | h
      · rw [← h,zero_mul]
      have he : (insert a s).filter (· ≤ a) = insert a s :=
        Finset.filter_true_of_mem (by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact le_rfl
          · exact (hlt i hi).le)
      have hd := hp a (Finset.mem_insert_self _ _) h
      rw [he] at hd
      exact mul_nonpos_of_nonneg_of_nonpos h0 hd
    have h2 := ih (fun i => w i - w a)
      (fun i hi => sub_nonneg.mpr (hm (hlt i hi).le)) (fun _ _ h => sub_le_sub_right (hm h) _)
      (fun i hi h => by
        have h' := hp i (Finset.mem_insert_of_mem hi) (h0.trans_lt (sub_pos.mp h))
        simpa [Finset.filter_insert,(hlt i hi).not_ge] using h')
    rw [Finset.sum_insert ha] at h1 ⊢
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum] at h2
    linarith

def remaining (z : Fin n → ℝ) (i : Fin n) :=
  1 - ∑ j ∈ Finset.univ.filter (· < i), z j

lemma prefix_sum (z : Fin n → ℝ) (i : Fin n) :
    (∑ j ∈ Finset.univ.filter (· ≤ i), z j) = z i + (1 - remaining z i) := by
  have he : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j
    simp [le_iff_eq_or_lt]
  rw [he,Finset.sum_insert (by simp),remaining,sub_sub_cancel]

lemma telescope (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i)
    (s : Finset (Fin n)) (hs : ∀ i ∈ s, ∀ j, j < i → j ∈ s)
    (h : ∑ i ∈ s, z i < 1) :
    (∏ i ∈ s, (1-z i/remaining z i)) = 1 - ∑ i ∈ s, z i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun ha => (hlt a ha).false
    have hs' (i : Fin n) (hi : i ∈ s) (j : Fin n) (hji : j < i) : j ∈ s :=
      (Finset.mem_insert.mp (hs i (Finset.mem_insert_of_mem hi) j hji)).resolve_left
        (hji.trans (hlt i hi)).ne
    have he : Finset.univ.filter (· < a) = s := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h => (Finset.mem_insert.mp
        (hs a (Finset.mem_insert_self _ _) i h)).resolve_left h.ne,hlt i⟩
    rw [Finset.sum_insert ha] at h
    have h' := (le_add_of_nonneg_left (hz a)).trans_lt h
    rw [Finset.prod_insert ha,ih hs' h',Finset.sum_insert ha,remaining,he,
      sub_mul,one_mul,div_mul_cancel₀ _ (sub_pos.mpr h').ne']
    ring

variable {z p w : Fin n → ℝ}

structure Ordered (z p w : Fin n → ℝ) : Prop where
  z0 : ∀ i, 0 ≤ z i
  p1 : ∀ i, p i ≤ 1
  w0 : ∀ i, 0 ≤ w i
  mono : Antitone w
  strict : ∀ i, 0 < w i → p i < 1
  bound : ∀ s : Finset (Fin n), ∑ i ∈ s, z i ≤ 1 - ∏ i ∈ s, (1-p i)

namespace Ordered
variable (h : Ordered z p w)
include h

lemma room (i : Fin n) : remaining z i ∈ Icc (z i) 1 := by
  have hh := h.bound (Finset.univ.filter (· ≤ i))
  rw [prefix_sum] at hh
  have hp := Finset.prod_nonneg (s := Finset.univ.filter (· ≤ i))
    (fun j _ => sub_nonneg.mpr (h.p1 j))
  exact ⟨by linarith, sub_le_self _ (Finset.sum_nonneg fun j _ => h.z0 j)⟩

lemma spare (i : Fin n) (hw : 0 < w i) : z i < remaining z i := by
  have hh := h.bound (Finset.univ.filter (· ≤ i))
  rw [prefix_sum] at hh
  have hp := Finset.prod_pos (s := Finset.univ.filter (· ≤ i))
    (fun j hj => sub_pos.mpr (h.strict j (hw.trans_le (h.mono (Finset.mem_filter.mp hj).2))))
  linarith

lemma prefix_nonpos (i : Fin n) (hw : 0 < w i) :
    ∑ j ∈ Finset.univ.filter (· ≤ i), (xi (z j/remaining z j) - xi (p j)) ≤ 0 := by
  let s := Finset.univ.filter (· ≤ i)
  have hw' (j : Fin n) (hj : j ∈ s) := hw.trans_le (h.mono (Finset.mem_filter.mp hj).2)
  have hp (j : Fin n) (hj : j ∈ s) := sub_pos.mpr (h.strict j (hw' j hj))
  have hq (j : Fin n) (hj : j ∈ s) : 0 < 1 - z j/remaining z j := by
    have hs := h.spare j (hw' j hj)
    exact sub_pos.mpr ((div_lt_one ((h.z0 j).trans_lt hs)).mpr hs)
  have hprod := Finset.prod_pos hp
  have hsum : ∑ j ∈ s, z j < 1 := (h.bound s).trans_lt (sub_lt_self _ hprod)
  have hle : (∏ j ∈ s, (1-p j)) ≤ ∏ j ∈ s, (1-z j/remaining z j) := by
    rw [telescope z h.z0 s (fun a ha j hj => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hj.le.trans (Finset.mem_filter.mp ha).2⟩) hsum]
    exact le_sub_comm.mp (h.bound s)
  have hl := log_le_log hprod hle
  rw [log_prod (fun j hj => (hp j hj).ne'),log_prod (fun j hj => (hq j hj).ne')] at hl
  simp only [xi, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  exact sub_nonpos.mpr (neg_le_neg hl)

lemma weighted_nonpos : ∑ i, w i * (xi (z i/remaining z i) - xi (p i)) ≤ 0 :=
  abel _ _ _ (fun i _ => h.w0 i) h.mono (fun i _ => h.prefix_nonpos i)

end Ordered
end Sharp.Windows.Profile
