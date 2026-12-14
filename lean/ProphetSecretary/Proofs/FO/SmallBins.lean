module

public import ProphetSecretary.Proofs.FO.SmallTrap

/-! The envelope and finite assertions for the dispersed-speed estimate,
free-order.tex:1990–2042. A column bound can use any prefix whose certified
loss exceeds the top endpoint of the bin. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology

namespace Sharp.FO.Small
open Loss
variable {n : ℕ} {a : Fin n → ℝ} {X : Family n}
variable {r z : Grid} {A : ℕ → ℕ → ℝ}

/-- Comparison with the minimum of 1−u and the maximum of the column
lines. The tail line is included by using the last column with bound one. -/
def Node (r z : Grid) (A : ℕ → ℕ → ℝ) (e u w : ℝ) :=
  1-u ≤ w ∨ (0 ≤ w ∧ z.x 1 - u ≤ z.x 1*w ∧
    ∀ j ≤ z.m, 0 < j → ∃ b, ColumnBound r z A j e b ∧ b-u ≤ z.x j*w)

lemma node_bound (hX : Regular X) (ha : Speeds a) (hg : root ∈ Ioo (0:ℝ) 1)
    (hq : q a ≤ 0.01) (hA : CellBound r z A) (hz : 0 < z.m)
    {e u w : ℝ} (he : slack X a r z A ≤ e) (hu : u ∈ Icc (0:ℝ) 1)
    (hw : Node r z A e u w) : W X a u ≤ w := by
  rcases hw with hw | ⟨hn,h0,hj⟩
  · exact (W_mem hX ha hu).2.trans hw
  rw [W_at hu]
  apply ciSup_le
  intro y
  have hy : 0 < y.val := y.property
  obtain ⟨j,hj',hcell⟩ := cell_exists z hy z.m le_rfl (fun h => (lt_irrefl _ h).elim)
  rw [div_le_iff₀ hy,mul_comm w]
  rcases Nat.eq_zero_or_pos j with h | h
  · subst j
    have hh := hcell.2 hz
    have hx : 0 < z.x 1 := hy.trans_le hh
    apply (mul_le_mul_iff_right₀ hx).mp
    linarith only [mul_le_mul_of_nonneg_right (T_le hX ha hy.le) hx.le,
      mul_le_mul_of_nonneg_left h0 hy.le, mul_le_mul_of_nonneg_right hh hu.1]
  · obtain ⟨b,hb,hb'⟩ := hj j hj' h
    exact (sub_le_sub_right (column hX ha hg hq hA hj' hcell he hb) u).trans
      (hb'.trans (mul_le_mul_of_nonneg_right hcell.1 hn))

lemma B_mono (hX : Regular X) (ha : Speeds a) {c d : ℝ}
    (hc : c ∈ Ico (0:ℝ) 1) (hd : d ∈ Ico (0:ℝ) 1) (h : c ≤ d) :
    B X a c ≤ B X a d := by
  apply intervalIntegral.integral_mono_on zero_le_one (cap_int hX ha hc) (cap_int hX ha hd)
  intro x hx
  rw [cap_at hx, cap_at hx]
  exact div_le_div_of_nonneg_left (W_mem hX ha hx).1
    (sub_pos.mpr ((mul_le_of_le_one_right hd.1 hx.2).trans_lt hd.2))
    (sub_le_sub_left (mul_le_mul_of_nonneg_right h hx.1) _)

def score (p y : ℝ) := ((0.74544034:ℝ)^2*1.45^2*p - 1.45*(1-0.74544034))/(1-1.45*y)

lemma by_score (hX : Regular X) (ha : Speeds a) (hg : root ∈ Ioo (0:ℝ) 0.74544034)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 0.1) {p : ℝ} (hp : B X a (0.74544034*1.45*y) ≤ p) :
    correction X root a y ≤ score p y := by
  have hc := scaled (show root ∈ Ioo (0:ℝ) 1 from ⟨hg.1,by linarith [hg.2]⟩) hy
  have hd := scaled (show (0.74544034:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num) hy
  have hm := (B_mono hX ha hc hd (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hg.2.le (by norm_num)) hy.1)).trans hp
  have hn : 0 ≤ B X a (root*1.45*y) :=
    intervalIntegral.integral_nonneg zero_le_one (fun u _ => (cap_mem hX ha hc u).1)
  apply div_le_div_of_nonneg_right _ (by linarith [hy.2])
  have hs : root^2 ≤ (0.74544034:ℝ)^2 := pow_le_pow_left₀ hg.1.le hg.2.le _
  have hv := mul_le_mul (mul_le_mul_of_nonneg_right hs
    (show (0:ℝ) ≤ 1.45^2 by norm_num)) hm hn (by norm_num)
  linarith [hg.2]

def node (m i : ℕ) := ((i:ℝ)/m)^2

def edge (m i : ℕ) := 4*node m i/5

lemma node_zero (m : ℕ) : node m 0 = 0 := by simp [node]
lemma node_last {m : ℕ} (hm : 0 < m) : node m m = 1 := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  simp [node,h.ne']

lemma node_strict {m : ℕ} (hm : 0 < m) : StrictMono (node m) := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  intro i j hij
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_right (by exact_mod_cast hij) h)
    (by positivity) (by decide)

lemma node_mem {m i : ℕ} (hm : 0 < m) (hi : i ≤ m) : node m i ∈ Icc (0:ℝ) 1 :=
  ⟨(node_zero m).symm.trans_le ((node_strict hm).monotone (Nat.zero_le i)),
    ((node_strict hm).monotone hi).trans_eq (node_last hm)⟩

lemma bin_exists {m : ℕ} (hm : 0 < m) {e : ℝ} (he : e ∈ Ico (0:ℝ) (4/5)) :
    ∃ k < m, e ∈ Icc (edge m k) (edge m (k+1)) := by
  have hh (i : ℕ) (hi : e < edge m i) :
      ∃ k < i, e ∈ Icc (edge m k) (edge m (k+1)) := by
    induction i with
    | zero => simp [edge,node_zero] at hi; exact (he.1.not_gt hi).elim
    | succ i ih =>
      rcases lt_or_ge e (edge m i) with h | h
      · obtain ⟨k,hk,hk'⟩ := ih h
        exact ⟨k,hk.trans (Nat.lt_succ_self _),hk'⟩
      · exact ⟨i,Nat.lt_succ_self _,h,hi.le⟩
  exact hh m (by simpa [edge,node_last hm] using he.2)

end Sharp.FO.Small
