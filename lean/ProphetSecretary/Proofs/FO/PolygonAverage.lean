module

public import ProphetSecretary.Proofs.FO.PolygonGrid

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Polygon
variable (g : Polygon) (p : LocalScore)

def raw (x t : ℝ) := ∫ w in (0:ℝ)..x, p.f w t

/-- The primitive of the cell-averaged score is the linear interpolation
of the original primitive. This lets us integrate over arbitrary partial cells. -/
def avg (x t : ℝ) := g.extVal (fun i => raw p (g.x i) t) (fun u => raw p u t) x

lemma avg_pt {i : ℕ} (hi : i < g.m) {u : ℝ} (hu : u ∈ unitI) (t : ℝ) :
    g.avg p (g.pt i u) t = mix u (raw p (g.x i) t) (raw p (g.x (i+1)) t) :=
  g.ext_pt _ _ hi hu

lemma avg_nod {i : ℕ} (hi : i ≤ g.m) (t : ℝ) :
    g.avg p (g.x i) t = raw p (g.x i) t :=
  g.ext_nod _ _ hi

lemma avg_tail {s : ℝ} (hs : g.x g.m ≤ s) (t : ℝ) :
    g.avg p s t = raw p s t :=
  g.ext_tail _ _ rfl hs

lemma raw_diff {x y t : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (ht : t ∈ unitI) :
    raw p y t - raw p x t = ∫ w in x..y, p.f w t :=
  sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
    (int_score p le_rfl hx ht) (int_score p hx h ht)).symm

lemma raw_block {i j : ℕ} (hj : j ≤ g.m) (h : i ≤ j) {t : ℝ} (ht : t ∈ unitI) :
    raw p (g.x j) t - raw p (g.x i) t = g.block p i j t :=
  raw_diff p (g.nod_nonneg (h.trans hj)) (g.nod_le hj h) ht

/-- Increasing differences and cell averaging (§blocks).
For two successive heights u ≥ t, the loss from averaging on the
suffix at t is covered by the gain on the prefix at u. The inequality
telescopes over all drops within a cell, giving the same rearrangement
as integrating the paper's two-point inequality. -/
lemma credit_mono {x : ℝ} (hx : 0 ≤ x) :
    MonotoneOn (fun t => g.avg p x t - raw p x t) unitI := by
  intro t ht u hu h
  rcases le_total (g.x g.m) x with h'|h'
  · simp [avg_tail _ _ h']
  obtain ⟨i,hi,c,hc,rfl⟩ := g.cell_exists hx h'
  have hg (j : ℕ) (hj : j ≤ g.m) : g.x j ∈ Icc 0 (g.x g.m) :=
    ⟨g.nod_nonneg hj, g.nod_le le_rfl hj⟩
  have cv := convex_primitive (L := g.x g.m) _
    ((increasing_differences p ht.1 h hu.2).mono Icc_subset_Ici_self)
  have m := cv.2 (hg i hi.le) (hg (i+1) hi) (sub_nonneg.mpr hc.2) hc.1 (sub_add_cancel _ _)
  have r (z : ℝ) (hz : 0 ≤ z) :
      (∫ w in (0:ℝ)..z, p.f w u - p.f w t) = raw p z u - raw p z t :=
    intervalIntegral.integral_sub (int_score p le_rfl hz hu) (int_score p le_rfl hz ht)
  simp only [smul_eq_mul] at m
  unfold pt mix at hx
  rw [r _ hx, r _ (hg i hi.le).1, r _ (hg (i+1) hi).1] at m
  dsimp only
  rw [g.avg_pt p hi hc, g.avg_pt p hi hc]
  unfold pt mix
  linarith only [m]

lemma raw_convex {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    ConvexOn ℝ unitI (fun t => raw p y t - raw p x t) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro t ht u hu c d hc hd hcd
  have hv := (convex_Icc (0:ℝ) 1) ht hu hc hd hcd
  simp only [smul_eq_mul] at hv ⊢
  rw [raw_diff p hx h hv, raw_diff p hx h ht, raw_diff p hx h hu,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((int_score p hx h ht).const_mul c)
      ((int_score p hx h hu).const_mul d)]
  exact intervalIntegral.integral_mono_on h (int_score p hx h hv)
    (((int_score p hx h ht).const_mul c).add ((int_score p hx h hu).const_mul d))
    (fun w hw => (convex_score p (hx.trans hw.1)).2 ht hu hc hd hcd)

lemma avg_convex (s e : ℝ) (hs : 0 ≤ s) (he : s < e) :
    ConvexOn ℝ unitI (fun t => g.avg p e t - g.avg p s t) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro t ht u hu c d hc hd hcd
  let f (z : ℝ) := c*g.avg p z t + d*g.avg p z u - g.avg p z (c*t+d*u)
  have mono : MonotoneOn f (Ici 0) := by
    apply g.mono_of_cells
    · intro i hi v hv
      unfold f
      simp only [g.avg_pt p hi hv, g.avg_nod p hi.le, g.avg_nod p hi, mix]
      ring
    · intro i hi
      have hh := (raw_convex p (g.nod_nonneg hi.le) (g.nod_le hi (Nat.le_succ i))).2
        ht hu hc hd hcd
      simp only [smul_eq_mul] at hh
      unfold f
      simp only [g.avg_nod p hi.le, g.avg_nod p hi]
      linarith only [hh]
    · intro x hx y hy hxy
      have hh := (raw_convex p ((g.nod_nonneg le_rfl).trans hx) hxy).2 ht hu hc hd hcd
      simp only [smul_eq_mul] at hh
      unfold f
      simp only [g.avg_tail p hx, g.avg_tail p hy]
      linarith only [hh]
  have h := mono hs (hs.trans he.le) he.le
  unfold f at h
  simp only [smul_eq_mul]
  linarith only [h]

lemma raw_tail_bound {x y t : ℝ} (hx : 0 ≤ x) (h : x ≤ y)
    (ht : t ∈ unitI) (hb : t ≤ 1 / g.x g.m) :
    raw p y t - raw p x t ≤ (y-x)*(t * tail p (g.x g.m)) := by
  rw [raw_diff p hx h ht, ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono_on h (int_score p hx h ht) intervalIntegrable_const
    (fun w hw => score_tail p (hx.trans hw.1) g.last ht.1 hb)

lemma avg_tail_bound {s e t : ℝ} (hs : 0 ≤ s) (h : s ≤ e)
    (ht : t ∈ unitI) (hb : t ≤ 1 / g.x g.m) :
    g.avg p e t - g.avg p s t ≤ (e-s)*(t * tail p (g.x g.m)) := by
  let f (z : ℝ) := z*(t * tail p (g.x g.m)) - g.avg p z t
  have mono : MonotoneOn f (Ici 0) := by
    apply g.mono_of_cells
    · intro i hi v hv
      unfold f
      simp only [g.avg_pt p hi hv, g.avg_nod p hi.le, g.avg_nod p hi]
      unfold pt mix
      ring
    · intro i hi
      unfold f
      simp only [g.avg_nod p hi.le, g.avg_nod p hi]
      linarith only [g.raw_tail_bound p (g.nod_nonneg hi.le)
        (g.nod_le hi (Nat.le_succ i)) ht hb]
    · intro x hx y hy hxy
      unfold f
      simp only [g.avg_tail p hx, g.avg_tail p hy]
      linarith only [g.raw_tail_bound p ((g.nod_nonneg le_rfl).trans hx) hxy ht hb]
  have hh := mono hs (hs.trans h) h
  unfold f at hh
  linarith only [hh]

end Sharp.FO.Polygon
