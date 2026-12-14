module

public import ProphetSecretary.Proofs.FO.PolygonAverage

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Polygon

/-- free-order.tex:1674–1710. At fixed fraction c, the height is a
length-weighted average. Convexity at this height gives the interpolation
error c(1-z) times the signed correction, where z weights the full block. -/
lemma correct_interpolation {w b c t u v L R : ℝ} (hw : 0 < w) (hb : 0 < b)
    (hc : c ∈ unitI) (hu : u ∈ unitI) (hv : v ∈ unitI)
    (mass : (w+c*b)*t = (1-c)*(w*u)+c*((w+b)*v))
    (P K G : ℝ → ℝ) (cv : ConvexOn ℝ unitI G)
    (eq : ∀ h ∈ unitI, G h = P h + c*K h)
    (short : P u ≤ L) (full : P v + K v ≤ R)
    (corr : P v + K v + (K u - K v - b*(P u-P v)/w) ≤ R) :
    G t ≤ mix c L R := by
  let z := c*(w+b)/(w+c*b)
  have hp := add_pos_of_pos_of_nonneg hw (mul_nonneg hc.1 hb.le)
  have h0 : 0 ≤ z := div_nonneg (mul_nonneg hc.1 (add_pos hw hb).le) hp.le
  have h1 : z ≤ 1 := (div_le_one hp).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right hc.2 hw.le])
  have hz : z*(w+c*b) = c*(w+b) := div_mul_cancel₀ _ hp.ne'
  have ht : t = (1-z)*u + z*v := by
    apply (mul_right_inj' hp.ne').mp
    linear_combination mass + (u-v)*hz
  have h := cv.2 hu hv (sub_nonneg.mpr h1) h0 (sub_add_cancel _ _)
  simp only [smul_eq_mul] at h
  rw [← ht, eq u hu, eq v hv] at h
  have identity :
      (1-z)*(P u+c*K u) + z*(P v+c*K v) =
        (1-c)*P u + c*((1-z)*(P v+K v+(K u-K v-b*(P u-P v)/w)) + z*(P v+K v)) := by
    field_simp
    linear_combination (P v - P u) * hz
  rw [identity] at h
  apply h.trans
  apply mix_le hc short
  have upper := mix_le (show z ∈ unitI from ⟨h0,h1⟩) corr full
  rwa [show mix z R R = R by unfold mix; ring] at upper

variable (g : Polygon) (p : LocalScore) (D : ℕ → ℝ)

def budget (s : ℝ) := g.extVal D (fun _ => D g.m) s
def OK (s e t : ℝ) := g.F s + (e-s)*t = g.F e →
    g.avg p e t - g.avg p s t ≤ g.budget D e - g.budget D s

lemma budget_pt {i : ℕ} (hi : i < g.m) {u : ℝ} (hu : u ∈ unitI) :
    g.budget D (g.pt i u) = mix u (D i) (D (i+1)) := g.ext_pt _ _ hi hu

lemma budget_nod {i : ℕ} (hi : i ≤ g.m) : g.budget D (g.x i) = D i :=
  g.ext_nod _ _ hi

lemma budget_tail {s : ℝ} (hs : g.x g.m ≤ s) : g.budget D s = D g.m :=
  g.ext_tail _ _ rfl hs

lemma F_pt {i : ℕ} (hi : i < g.m) {u : ℝ} (hu : u ∈ unitI) :
    g.F (g.pt i u) = mix u (g.F (g.x i)) (g.F (g.x (i+1))) := g.affine i hi u hu

lemma width_pos {i j : ℕ} (hj : j ≤ g.m) (h : i < j) : 0 < g.width i j :=
  sub_pos.mpr (g.nod_lt hj h)

lemma mass_ht {i j : ℕ} (hj : j ≤ g.m) (h : i < j) :
    g.width i j * g.ht i j = g.F (g.x j) - g.F (g.x i) :=
  mul_div_cancel₀ _ (g.width_pos hj h).ne'

lemma ht_mem {i j : ℕ} (hj : j ≤ g.m) (h : i < j) : g.ht i j ∈ unitI := by
  have hw := g.width_pos hj h
  have hi := g.nod_nonneg (h.le.trans hj)
  have hij := g.nod_le hj h.le
  exact ⟨div_nonneg (sub_nonneg.mpr (g.F_mono hi (hi.trans hij) hij)) hw.le,
    (div_le_one hw).mpr (g.F_slope _ _ hi hij)⟩

lemma S_block (i j : ℕ) : g.block p i j (g.ht i j) ≤ g.S p i j := by
  unfold S
  dsimp only
  split_ifs <;> grind

lemma S_correct {i j k l r : ℕ} (h : j ≠ i+1)
    (ord : (k = j-1 ∧ l = i ∧ r = j-1) ∨ (k = i ∧ l = i+1 ∧ r = j)) :
    g.block p i j (g.ht i j) + g.correction p i j k l r ≤ g.S p i j := by
  unfold S
  dsimp only
  rw [ite_eq_right h]
  split <;> grind

variable (hD : ∀ j ≤ g.m, ∀ i < j, D i + g.S p i j ≤ D j)
include hD

lemma node_bound {i j : ℕ} (hj : j ≤ g.m) (h : i < j) :
    g.block p i j (g.ht i j) ≤ D j - D i :=
  (g.S_block p i j).trans (le_sub_iff_add_le'.mpr (hD j hj i h))

lemma partial_block {i j k l r : ℕ} {s e t c : ℝ}
    (hj : j ≤ g.m) (h : i < j) (hn : j ≠ i+1) (hr : r ≤ g.m) (hl : l < r)
    (hk : k < g.m) (hc : c ∈ unitI) (hs : 0 ≤ s) (hse : s < e)
    (ord : (k = j-1 ∧ l = i ∧ r = j-1) ∨ (k = i ∧ l = i+1 ∧ r = j))
    (width : g.width i j = g.width l r + g.width k (k+1))
    (mass : (g.width l r + c*g.width k (k+1))*t =
      (1-c)*(g.F (g.x r)-g.F (g.x l)) + c*(g.F (g.x j)-g.F (g.x i)))
    (eq : ∀ u ∈ unitI, g.avg p e u - g.avg p s u =
      g.block p l r u + c * g.block p k (k+1) u)
    (split : ∀ u ∈ unitI, g.block p i j u = g.block p l r u + g.block p k (k+1) u)
    (bd : g.budget D e - g.budget D s = mix c (D r - D l) (D j - D i)) :
    g.avg p e t - g.avg p s t ≤ g.budget D e - g.budget D s := by
  rw [bd]
  have hu := g.ht_mem hr hl
  have hv := g.ht_mem hj h
  refine correct_interpolation (g.width_pos hr hl) (g.width_pos hk (Nat.lt_succ_self _))
    (t := t) hc hu hv ?_ (g.block p l r) (g.block p k (k+1)) (fun t => g.avg p e t - g.avg p s t) (g.avg_convex p s e hs hse) eq (g.node_bound p D hD hr hl) ?_ ?_
  · rw [← width, g.mass_ht hr hl, g.mass_ht hj h]
    exact mass
  · rw [← split _ hv]
    exact g.node_bound p D hD hj h
  · rw [← split _ hv]
    exact (g.S_correct p hn ord).trans (le_sub_iff_add_le'.mpr (hD j hj i h))

lemma same_cell {i : ℕ} (hi : i < g.m) {u v t : ℝ} (hu : u ∈ unitI) (hv : v ∈ unitI)
    (h : u ≤ v) : g.OK p D (g.pt i u) (g.pt i v) t := by
  intro mass
  rcases h.eq_or_lt with rfl|h
  · simp
  have hpos := mul_pos (sub_pos.mpr h) (g.width_pos hi (Nat.lt_succ_self _))
  have teq : t = g.ht i (i+1) := by
    apply (mul_right_inj' hpos.ne').mp
    rw [mul_assoc (v-u) _ (g.ht _ _), g.mass_ht hi (Nat.lt_succ_self _)]
    rw [g.F_pt hi hu,g.F_pt hi hv] at mass
    unfold width pt mix at *
    linarith only [mass]
  rw [teq,g.avg_pt p hi hu,g.avg_pt p hi hv,g.budget_pt D hi hu,g.budget_pt D hi hv]
  have hh := g.node_bound p D hD hi (Nat.lt_succ_self _)
  rw [← g.raw_block p hi (Nat.le_succ _) (g.ht_mem hi (Nat.lt_succ_self _))] at hh
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h.le)]

lemma partial_right {i j : ℕ} (hj : j < g.m) (h : i ≤ j) {v : ℝ} (hv : v ∈ unitI)
    (t : ℝ) : g.OK p D (g.x i) (g.pt j v) t := by
  rcases h.eq_or_lt with rfl|h
  · simpa using g.same_cell p D hD hj (t := t) (show (0:ℝ) ∈ unitI from ⟨le_rfl,zero_le_one⟩) hv hv.1
  intro mass
  have hi := h.le.trans hj.le
  have hs := g.nod_nonneg hi
  have hse := (g.nod_lt hj.le h).trans_le (g.pt_mem hj hv).1
  refine g.partial_block p D hD (t := t) hj (h.trans (Nat.lt_succ_self j)) (by omega)
    hj.le h hj hv hs hse (.inl ⟨rfl,rfl,rfl⟩) ?_ ?_ ?_ ?_ ?_
  · unfold width; ring
  · rw [g.F_pt hj hv] at mass
    unfold width pt mix at *
    linarith only [mass]
  · intro u hu
    rw [g.avg_pt p hj hv, g.avg_nod p hi, ← g.raw_block p hj.le h.le hu,
      ← g.raw_block p hj (Nat.le_succ _) hu]
    unfold mix; ring
  · intro u hu
    rw [← g.raw_block p hj (h.trans (Nat.lt_succ_self j)).le hu,
      ← g.raw_block p hj.le h.le hu, ← g.raw_block p hj (Nat.le_succ _) hu]
    ring
  · rw [g.budget_pt D hj hv,g.budget_nod D hi]
    unfold mix; ring

lemma partial_left {i j : ℕ} (hj : j ≤ g.m) (h : i < j) {u : ℝ} (hu : u ∈ unitI)
    (t : ℝ) : g.OK p D (g.pt i u) (g.x j) t := by
  have hi := h.trans_le hj
  rcases Nat.eq_or_lt_of_le h with rfl|h'
  · simpa using g.same_cell p D hD hi (t := t) hu (show (1:ℝ) ∈ unitI from ⟨zero_le_one,le_rfl⟩) hu.2
  intro mass
  have hs := (g.nod_nonneg hi.le).trans (g.pt_mem hi hu).1
  have hse := (g.pt_mem hi hu).2.trans_lt (g.nod_lt hj h')
  have hc : 1-u ∈ unitI := ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
  refine g.partial_block p D hD (t := t) hj h (by omega)
    hj h' hi hc hs hse (.inr ⟨rfl,rfl,rfl⟩) ?_ ?_ ?_ ?_ ?_
  · unfold width; ring
  · rw [g.F_pt hi hu] at mass
    unfold width pt mix at *
    linarith only [mass]
  · intro v hv
    rw [g.avg_pt p hi hu,g.avg_nod p hj, ← g.raw_block p hj h'.le hv,
      ← g.raw_block p hi (Nat.le_succ _) hv]
    unfold mix; ring
  · intro v hv
    rw [← g.raw_block p hj h.le hv, ← g.raw_block p hj h'.le hv,
      ← g.raw_block p hi (Nat.le_succ _) hv]
    ring
  · rw [g.budget_pt D hi hu, g.budget_nod D hj]
    unfold mix; ring

end Sharp.FO.Polygon
