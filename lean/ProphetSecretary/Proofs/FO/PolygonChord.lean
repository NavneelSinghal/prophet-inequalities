module

public import ProphetSecretary.Proofs.FO.PolygonCorrection

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Polygon

lemma hit_side {x d : ℝ} (hx : x ∈ unitI) (hd : d ≠ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ (∀ t ∈ Icc 0 r, x + d*t ∈ unitI) ∧ (x+d*r = 0 ∨ x+d*r = 1) := by
  rcases hd.lt_or_gt with h|h
  · have eq : d * (-x / d) = -x := mul_div_cancel₀ _ hd
    refine ⟨-x/d, div_nonneg_of_nonpos (neg_nonpos.mpr hx.1) h.le, ?_, .inl (by linarith)⟩
    intro t ht
    exact ⟨by linarith only [eq, mul_le_mul_of_nonpos_left ht.2 h.le],
      by linarith only [hx.2, mul_nonpos_of_nonpos_of_nonneg h.le ht.1]⟩
  · have eq : d * ((1-x) / d) = 1-x := mul_div_cancel₀ _ hd
    refine ⟨(1-x)/d, div_nonneg (sub_nonneg.mpr hx.2) h.le, ?_, .inr (by linarith)⟩
    intro t ht
    exact ⟨add_nonneg hx.1 (mul_nonneg h.le ht.1),
      by linarith only [eq, mul_le_mul_of_nonneg_left ht.2 h.le]⟩

lemma hit_box {u v d f : ℝ} (hu : u ∈ unitI) (hv : v ∈ unitI) (hne : d ≠ 0 ∨ f ≠ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ u+d*r ∈ unitI ∧ v+f*r ∈ unitI ∧
      ((u+d*r = 0 ∨ u+d*r = 1) ∨ (v+f*r = 0 ∨ v+f*r = 1)) := by
  by_cases hd : d = 0
  · obtain ⟨s,hs,hs',hb⟩ := hit_side hv (hne.resolve_left (not_not.mpr hd))
    exact ⟨s,hs,by simpa [hd],hs' _ (right_mem_Icc.mpr hs),.inr hb⟩
  obtain ⟨r,hr,hr',ha⟩ := hit_side hu hd
  by_cases hf : f = 0
  · exact ⟨r,hr,hr' _ (right_mem_Icc.mpr hr),by simpa [hf],.inl ha⟩
  obtain ⟨s,hs,hs',hb⟩ := hit_side hv hf
  rcases le_total r s with h|h
  · exact ⟨r,hr,hr' _ (right_mem_Icc.mpr hr),hs' _ ⟨hr,h⟩,.inl ha⟩
  · exact ⟨s,hs,hr' _ ⟨hs,h⟩,hs' _ (right_mem_Icc.mpr hs),.inr hb⟩

/-- At fixed chord slope, the constraint and score are affine on the
rectangle of endpoint fractions (free-order.tex:1642). Move along the
constraint line in the direction in which the score excess increases. -/
lemma rectangle (a b c d P Q R S : ℝ)
    (side : ∀ u ∈ unitI, ∀ v ∈ unitI, ((u=0 ∨ u=1) ∨ (v=0 ∨ v=1)) →
      mix u a b = mix v c d → mix v R S ≤ mix u P Q)
    {u v : ℝ} (hu : u ∈ unitI) (hv : v ∈ unitI)
    (h : mix u a b = mix v c d) : mix v R S ≤ mix u P Q := by
  have move : ∃ i j : ℝ, (i ≠ 0 ∨ j ≠ 0) ∧ (b-a)*i = (d-c)*j := by
    by_cases h₁ : b-a = 0
    · exact ⟨1,0,.inl one_ne_zero,by simp [h₁]⟩
    exact ⟨d-c,b-a,.inr h₁,mul_comm _ _⟩
  obtain ⟨i,j,hij,heq⟩ := move
  have good : ∃ k l : ℝ, (k ≠ 0 ∨ l ≠ 0) ∧ (b-a)*k = (d-c)*l ∧ (Q-P)*k ≤ (S-R)*l := by
    rcases le_total ((Q-P)*i) ((S-R)*j) with hh|hh
    · exact ⟨i,j,hij,heq,hh⟩
    · exact ⟨-i,-j, by simpa, by simp only [mul_neg,heq], by simpa using hh⟩
  obtain ⟨k,l,hn,hkl,hle⟩ := good
  obtain ⟨r,hr,hu',hv',hb⟩ := hit_box hu hv hn
  have bnd := side _ hu' _ hv' hb (by unfold mix at *; linear_combination h + r*hkl)
  unfold mix at *
  linarith only [bnd,mul_le_mul_of_nonneg_right hle hr]

variable (g : Polygon) (p : LocalScore) (D : ℕ → ℝ)
  (hD : ∀ j ≤ g.m, ∀ i < j, D i + g.S p i j ≤ D j)

lemma OK_mix {i j : ℕ} (hi : i < g.m) (hj : j < g.m) (t : ℝ) {u v : ℝ}
    (hu : u ∈ unitI) (hv : v ∈ unitI) :
    g.OK p D (g.pt i u) (g.pt j v) t ↔
      (mix u (g.F (g.x i) - g.x i*t) (g.F (g.x (i+1)) - g.x (i+1)*t) =
       mix v (g.F (g.x j) - g.x j*t) (g.F (g.x (j+1)) - g.x (j+1)*t) →
       mix v (raw p (g.x j) t - D j) (raw p (g.x (j+1)) t - D (j+1)) ≤
       mix u (raw p (g.x i) t - D i) (raw p (g.x (i+1)) t - D (i+1))) := by
  rw [OK,g.F_pt hi hu,g.F_pt hj hv,g.avg_pt p hi hu,g.avg_pt p hj hv,
    g.budget_pt D hi hu,g.budget_pt D hj hv]
  unfold pt mix
  constructor <;> intro H h <;> linarith only [H (by linarith only [h])]

include hD

lemma two_partial {i j : ℕ} (hj : j < g.m) (h : i < j) {u v : ℝ}
    (hu : u ∈ unitI) (hv : v ∈ unitI) (t : ℝ) : g.OK p D (g.pt i u) (g.pt j v) t := by
  have hi := h.trans hj
  rw [g.OK_mix p D hi hj t hu hv]
  refine rectangle _ _ _ _ _ _ _ _ ?_ hu hv
  intro x hx y hy bd
  rw [← g.OK_mix p D hi hj t hx hy]
  rcases bd with (rfl|rfl)|(rfl|rfl)
  · rw [pt_zero]; exact g.partial_right p D hD hj h.le hy t
  · rw [pt_one]; exact g.partial_right p D hD hj h hy t
  · rw [pt_zero]; exact g.partial_left p D hD hj.le h hx t
  · rw [pt_one]; exact g.partial_left p D hD hj (h.trans (Nat.lt_succ_self _)) hx t

lemma budget_tail_node {i : ℕ} (hi : i ≤ g.m) :
    (1-g.F (g.x i)) * tail p (g.x g.m) ≤ D g.m - D i := by
  rcases hi.eq_or_lt with rfl|h
  · simp [g.flat _ le_rfl]
  · have hh := hD g.m le_rfl i h
    unfold S at hh
    simp only [ite_true] at hh
    exact (le_max_right _ _).trans (le_sub_iff_add_le'.mpr hh)

lemma budget_tail_point {s : ℝ} (hs : 0 ≤ s) :
    (1-g.F s) * tail p (g.x g.m) ≤ D g.m - g.budget D s := by
  rcases le_total (g.x g.m) s with h|h
  · simp [g.flat _ h,g.budget_tail D h]
  obtain ⟨i,hi,u,hu,rfl⟩ := g.cell_exists hs h
  have hh := mix_le hu (g.budget_tail_node p D hD hi.le) (g.budget_tail_node p D hD hi)
  rw [g.F_pt hi hu,g.budget_pt D hi hu]
  unfold mix at *
  linarith only [hh]

lemma beyond {s e t : ℝ} (hs : 0 ≤ s) (h : s < e) (he : g.x g.m ≤ e) (ht : t ∈ unitI) :
    g.OK p D s e t := by
  intro mass
  rw [g.flat e he] at mass
  have pe := zero_lt_one.trans_le (g.last.trans he)
  have heq : s = (1-s/e)*0 + (s/e)*e := by rw [mul_zero,zero_add,div_mul_cancel₀ _ pe.ne']
  have conc := g.concave 0 le_rfl e pe.le (s/e) ⟨div_nonneg hs pe.le,(div_le_one pe).mpr h.le⟩
  rw [← heq, g.flat e he, g.zero, mul_zero,zero_add,mul_one] at conc
  have b : t ≤ 1/e := by
    apply (le_div_iff₀ pe).mpr
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr h)).mp
    have := (div_le_iff₀ pe).mp conc
    linear_combination this + e*mass
  have hb := b.trans (one_div_le_one_div_of_le (zero_lt_one.trans_le g.last) he)
  rw [g.budget_tail D he]
  apply (g.avg_tail_bound p hs h.le ht hb).trans
  rw [← mul_assoc, show (e-s)*t = 1-g.F s by linarith only [mass]]
  exact g.budget_tail_point p D hD hs

/-- Every block satisfies the interpolated recurrence (free-order.tex:1624). -/
theorem arbitrary_block (s e t : ℝ) (hs : 0 ≤ s) (h : s < e) (ht : t ∈ unitI) :
    g.OK p D s e t := by
  rcases le_total (g.x g.m) e with he|he
  · exact g.beyond p D hD hs h he ht
  obtain ⟨i,hi,u,hu,rfl⟩ := g.cell_exists hs (h.le.trans he)
  obtain ⟨j,hj,v,hv,rfl⟩ := g.cell_exists (hs.trans h.le) he
  rcases lt_trichotomy i j with hij|rfl|hij
  · exact g.two_partial p D hD hj hij hu hv t
  · exact g.same_cell p D hD hi hu hv (g.pt_mono hi h.le)
  · exact False.elim (h.not_ge ((g.pt_mem hj hv).2.trans
      ((g.nod_le hi.le hij).trans (g.pt_mem hi hu).1)))

end Sharp.FO.Polygon
