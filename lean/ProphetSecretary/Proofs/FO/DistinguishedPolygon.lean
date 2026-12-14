module

public import ProphetSecretary.Proofs.FO.DistinguishedVertices

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Big

/-- Parameters of C₊ for a rectangle with upper limits D and V.
j and k represent the two integer parts. Only the displayed inequalities
are needed from the arithmetic used to obtain them. -/
structure Shape where
  D : ℝ
  V : ℝ
  w : ℝ
  l : ℝ
  j : ℕ
  k : ℕ
  hd : 0 ≤ D
  rem : 1-j*D ∈ Icc 0 D
  hw : w ∈ Icc 0 D
  hl : 0 ≤ l
  hk : 0 < k
  total : k*D+w+l = 1
  cap : min (D^2+V) (j*D^2+(1-j*D)^2) ≤ k*D^2+w^2

namespace Shape
variable (c : Shape)

def bound := common c.D c.w c.l c.k

lemma major_speed {n : ℕ} {a : Fin n → ℝ} (ha : Speeds a) (k : Fin n)
    (hk : ∀ i, a i ≤ a k) (hd : a k ≤ c.D) (hv : other a k ≤ c.V)
    {x : ℝ} (hx : 0 < x) : x*(1-∏ i, max (1-a i/x) 0) ≤ c.bound x := by
  have b (i : Fin n) := (hk i).trans hd
  have qeq : (a k)^2 + other a k = q a :=
    Finset.add_sum_erase Finset.univ (fun i => (a i)^2) (Finset.mem_univ _)
  have sup : q a ≤ c.D^2+c.V := qeq.ge.trans
    (add_le_add (pow_le_pow_left₀ (ha.1 k).le hd 2) hv)
  have q' := (le_min sup (sq_cap ha c.hd b c.j c.rem)).trans c.cap
  unfold bound
  rw [show c.l = 1-c.k*c.D-c.w by linarith only [c.total]]
  exact common_major ha c.hd c.hw b q' hx

lemma bound_one {x : ℝ} (hx : 0 < x) : c.bound x ≤ 1 :=
  common_one c.hk c.hw c.hl c.total hx

lemma bound_x {x : ℝ} (hx : 0 < x) : c.bound x ≤ x := by
  unfold bound common
  split
  · exact le_rfl
  next h =>
    have d := le_of_not_ge h
    have a := sub_nonneg.mpr ((div_le_one hx).mpr d)
    have b := sub_nonneg.mpr ((div_le_one hx).mpr (c.hw.2.trans d))
    exact mul_le_of_le_one_right hx.le (sub_le_self _
      (mul_nonneg (mul_nonneg (pow_nonneg a _) b) (exp_pos _).le))

/-- Each cell lies on the initial or final line, or both ordinates are
above the common tangent shared by their two neighboring line pairs. -/
def Faces (v : Vertices) : Prop :=
  ∀ i < v.m, (v.x i ≤ v.y i ∧ v.x (i+1) ≤ v.y (i+1)) ∨
    (1 ≤ v.y i ∧ 1 ≤ v.y (i+1)) ∨
    ∃ z > c.D, ∀ j ∈ ({i,i+1} : Set ℕ),
      nu c.D c.w c.l c.k z + sigma c.D c.w c.l c.k z*v.x j ≤ v.y j

lemma on_segment (v : Vertices) (hf : c.Faces v) {i : ℕ} (hi : i < v.m)
    {u : ℝ} (hu : u ∈ Polygon.unitI) (hx : 0 < v.polygon.pt i u) :
    c.bound (v.polygon.pt i u) ≤ v.polygon.F (v.polygon.pt i u) := by
  rw [v.polygon.F_pt hi hu]
  change _ ≤ Polygon.mix u (v.envelope (v.x i)) (v.envelope (v.x (i+1)))
  rw [v.at_node hi.le,v.at_node hi]
  rcases hf i hi with a|b|⟨z,hz,h⟩
  · exact (c.bound_x hx).trans (Polygon.mix_le hu a.1 a.2)
  · exact (c.bound_one hx).trans (Polygon.mix_const_le hu b.1 b.2)
  · apply (common_tangent c.hk c.hw c.hl hz hx).trans
    apply le_trans _ (Polygon.mix_le hu (h i (by simp)) (h (i+1) (by simp)))
    change _ + _ * Polygon.mix u (v.x i) (v.x (i+1)) ≤ _
    unfold Polygon.mix
    exact le_of_eq (by ring)

lemma above (v : Vertices) (hf : c.Faces v) {x : ℝ} (hx : 0 < x) :
    c.bound x ≤ v.polygon.F x := by
  rcases le_total (v.x v.m) x with h|h
  · rw [v.polygon.flat _ h]
    exact c.bound_one hx
  obtain ⟨i,hi,u,hu,rfl⟩ := v.polygon.cell_exists hx.le h
  exact c.on_segment v hf hi hu hx

/-- Supplies the law-independent majorization field of Box.Valid. -/
theorem polygon_major (v : Vertices) (hf : c.Faces v) {n : ℕ} {a : Fin n → ℝ}
    (ha : Speeds a) (k : Fin n) (hk : ∀ i, a i ≤ a k)
    (hd : a k ≤ c.D) (hv : other a k ≤ c.V) (s : ℝ) (hs : 0 < s) :
    s*(1-∏ i, max (1-a i/s) 0) ≤ v.polygon.F s :=
  (c.major_speed ha k hk hd hv hs).trans (c.above v hf hs)

end Shape
end Sharp.FO.Big
