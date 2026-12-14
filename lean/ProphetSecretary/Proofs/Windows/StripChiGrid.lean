module

public import ProphetSecretary.Proofs.Windows.StripChi
public import ProphetSecretary.Proofs.Windows.StripNodes
import Mathlib.Tactic.Linarith

/-! Construction of the step functions used for the discount on a
distinguished prefix. The old weight before rescaling is integrated
exactly on each interval. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Sharp.Windows.Strip.WeightsMesh
open StripDP Single

variable {a : Test} {i j : ℕ} {f : Fn} {w W χ : ℕ → ℝ} {c : ℝ}

theorem Constant.int (hf : Constant a f w) (hm : 0 < a.m) (hi : i ≤ a.m) :
    IntervalIntegrable f volume 0 (a.t i) := by
  rw [← node_zero a]
  refine IntervalIntegrable.trans_iterate (a:=a.t) (fun k hk => ?_)
  refine (intervalIntegrable_const (c:=w k)).congr_uIoo ?_
  rw [uIoo_of_le ((node_mono hm).monotone (Nat.le_succ k))]
  exact fun _ hy => (hf k (hk.trans_le hi) _ (Ioo_subset_Ico_self hy)).symm

theorem ae_nodes {P : ℝ → Prop} (hm : 0 < a.m) (hi : i ≤ a.m)
    (h : ∀ k < i, ∀ x ∈ Ico (a.t k) (a.t (k+1)), P x) :
    ∀ᵐ x ∂volume.restrict (Icc 0 (a.t i)), P x := by
  rw [← restrict_Ico_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  have he := ((node_mono hm).monotone hi).trans_eq (node_end hm)
  obtain ⟨k,hk⟩ := half_open hm (show x ∈ Ico (0:ℝ) 1 from ⟨hx.1,hx.2.trans_le he⟩)
  exact h _ ((node_mono hm).lt_iff_lt.mp (hk.1.trans_lt hx.2)) x hk

theorem ae_unit_nodes {P : ℝ → Prop} (hm : 0 < a.m)
    (h : ∀ k < a.m, ∀ x ∈ Ico (a.t k) (a.t (k+1)), P x) : ∀ᵐ x ∂uniform, P x := by
  unfold uniform
  rw [restrict_Ioc_eq_restrict_Icc,← node_end hm]
  exact ae_nodes hm le_rfl h

def prim (a : Test) (w : ℕ → ℝ) (x : ℝ) :=
  ∫ t in (0:ℝ)..x, WeightsMesh.step a.m w t

theorem prim_cell (hm : 0 < a.m) (hi : i < a.m) {x : ℝ}
    (hx : x ∈ Icc (a.t i) (a.t (i+1))) :
    prim a w x = prim a w (a.t i) + (x-a.t i)*w i := by
  have hs := step_constant hm w
  have hc : EqOn (WeightsMesh.step a.m w) (fun _ => w i) (Ioo (a.t i) x) :=
    fun _ hy => hs i hi _ ⟨hy.1.le,hy.2.trans_le hx.2⟩
  have hwi : IntervalIntegrable (WeightsMesh.step a.m w) volume (a.t i) x := by
    refine (intervalIntegrable_const (c:=w i)).congr_uIoo ?_
    rw [uIoo_of_le hx.1]
    exact hc.symm
  unfold prim
  rw [← intervalIntegral.integral_add_adjacent_intervals (hs.int hm hi.le) hwi,
    intervalIntegral.integral_congr_Ioo_of_le hx.1 hc,intervalIntegral.integral_const,smul_eq_mul]

theorem prim_affine (hm : 0 < a.m) (w : ℕ → ℝ) : Affine a (prim a w) := by
  intro i hi z hz
  have ht := (node_mono hm).monotone (Nat.le_succ i)
  have he : a.t (i+1) ∈ Icc (a.t i) (a.t (i+1)) := ⟨ht,le_rfl⟩
  rw [prim_cell hm hi (line_mem (left_mem_Icc.mpr ht) he hz),prim_cell hm hi he]
  unfold line
  ring

theorem prim_node (hm : 0 < a.m) (hi : i ≤ a.m) :
    prim a w (a.t i) = (∑ k ∈ Finset.range i, w k)/a.m := by
  induction i with
  | zero => simp [prim,node_zero]
  | succ i ih =>
    have hpos : (0:ℝ) < a.m := Nat.cast_pos.mpr hm
    have hw : a.t (i+1)-a.t i = 1/a.m := by unfold Test.t; push_cast; ring
    rw [prim_cell hm hi (right_mem_Icc.mpr ((node_mono hm).monotone (Nat.le_succ i))),
      hw,ih (Nat.le_of_succ_le hi),Finset.sum_range_succ]
    ring

theorem below_grid (ha : a.valid) (hi : i ≤ a.m)
    (hp : Positive a.p.L 1 (a.t i)) (hw : Constant a a.p.W W)
    (hd : ∀ k < i, w k ∈ Icc 0 (dens a.p.L 1 (a.t i) (a.t (k+1))))
    (hs : ∀ k < i, c*χ k ≤ W k) :
    Chi.Below a a.p.L (a.t i) (a.t i) c (WeightsMesh.step a.m w) (prim a χ) := by
  have h : Grid.Valid a := ⟨ha⟩
  have he := step_constant ha.1 w
  have hc := step_constant ha.1 χ
  refine Chi.Below.of_weights h.hp (h.t_unit hi) (he.int ha.1 hi) ?_ (hc.int ha.1 hi) ?_
  · apply ae_nodes ha.1 hi
    intro k hk x hx
    rw [he k (hk.trans_le hi) _ hx]
    have hx' : x ∈ Icc 0 (a.t i) := ⟨(h.t_unit ((hk.trans_le hi).le)).1.trans hx.1,
      hx.2.le.trans (h.t_mono.monotone hk)⟩
    have hy : a.t (k+1) ∈ Icc 0 (a.t i) :=
      ⟨(h.t_unit (Nat.le_trans hk hi)).1,h.t_mono.monotone hk⟩
    have hz := zeta_mono hp.cont (fun z hz => (hp.pos z hz).le) zero_le_one hp.hy hx' hy hx.2.le
    exact ⟨(hd k hk).1,(hd k hk).2.trans (one_div_le_one_div_of_le
      (sq_pos_of_pos (hp.zpos x hx')) (pow_le_pow_left₀ (hp.zpos x hx').le hz 2))⟩
  · apply ae_nodes ha.1 hi
    intro k hk x hx
    rw [hc k (hk.trans_le hi) _ hx,hw k (hk.trans_le hi) _ hx]
    exact hs k hk

end Sharp.Windows.Strip.WeightsMesh
