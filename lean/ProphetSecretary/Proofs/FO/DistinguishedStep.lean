module

public import ProphetSecretary.Proofs.FO.DistinguishedPolygon
public import ProphetSecretary.Proofs.FO.DistinguishedPrimitive

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Big
open Polygon

lemma nodeP_mem (p : LocalScore) {x : ℝ} (hx : 0 ≤ x) : nodeP p x ∈ Icc 0 x := by
  have iy := int_y p le_rfl hx
  have h := intervalIntegral.integral_mono_on hx iy (intervalIntegrable_const (c := (1:ℝ)))
    (fun _ hw => (p.hy hw.1).2)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at h
  exact ⟨sub_nonneg.mpr h,sub_le_self _
    (intervalIntegral.integral_nonneg hx (fun _ hw => (p.hy hw.1).1))⟩

/-- A rectangle's parameters and the y values on the m cells. -/
structure StepScore (g : Polygon) where
  a : ℝ
  B : ℝ
  cost : ℝ
  y : ℕ → ℝ
  ha : a ∈ Ioo 0 1
  hB : 0 ≤ B
  hc : cost ∈ Ioc 0 1
  hy : ∀ i < g.m, y i ∈ unitI
  dec : ∀ i, i+1 < g.m → y (i+1) ≤ y i

namespace StepScore
variable {g : Polygon} (s : StepScore g)

def idx (g : Polygon) (x : ℝ) := sSup {i : ℕ | i ≤ g.m ∧ g.x i ≤ x}
def level (i : ℕ) := if i < g.m then s.y i else 0

lemma idx_set {x : ℝ} (hx : 0 ≤ x) : {i : ℕ | i ≤ g.m ∧ g.x i ≤ x}.Nonempty :=
  ⟨0,Nat.zero_le _,by rwa [g.start]⟩

lemma idx_mono : MonotoneOn (idx g) (Ici 0) := by
  intro x hx z _ h
  apply csSup_le (idx_set hx)
  intro i hi
  exact le_csSup ⟨g.m, fun _ hj => hj.1⟩ ⟨hi.1,hi.2.trans h⟩

lemma idx_cell {i : ℕ} (hi : i < g.m) {x : ℝ} (hx : x ∈ Ico (g.x i) (g.x (i+1))) :
    idx g x = i := by
  have mem : i ∈ {j : ℕ | j ≤ g.m ∧ g.x j ≤ x} := ⟨hi.le,hx.1⟩
  apply le_antisymm _ (le_csSup (s := {j : ℕ | j ≤ g.m ∧ g.x j ≤ x}) ⟨g.m,fun _ hj => hj.1⟩ mem)
  apply csSup_le ⟨i,mem⟩
  intro j hj
  exact le_of_not_gt (fun h => hx.2.not_ge ((g.nod_le hj.1 h).trans hj.2))

lemma level_mem (i : ℕ) : s.level i ∈ unitI := by
  rw [level]
  split
  · next hi => exact s.hy i hi
  · exact ⟨le_rfl,zero_le_one⟩

lemma level_anti : Antitone s.level := by
  apply antitone_nat_of_succ_le
  intro i
  by_cases h : i+1 < g.m
  · rw [level,level,ite_eq_left h,ite_eq_left ((Nat.lt_succ_self _).trans h)]
    exact s.dec i h
  · rw [level,ite_eq_right h]
    exact (s.level_mem i).1

def score : LocalScore where
  a := s.a
  B := s.B
  cost := s.cost
  y := fun x => s.level (idx g x)
  ha := s.ha
  hB := s.hB
  hc := s.hc
  hy := fun _ _ => s.level_mem _
  anti := fun _ hx _ hy h => s.level_anti (idx_mono hx hy h)

lemma on_cell {i : ℕ} (hi : i < g.m) {x : ℝ} (hx : x ∈ Ico (g.x i) (g.x (i+1))) :
    s.score.y x = s.y i := by
  change s.level _ = _
  rw [idx_cell hi hx, level, ite_eq_left hi]

lemma off_grid {x : ℝ} (hx : g.x g.m ≤ x) : s.score.y x = 0 := by
  have h : g.m ≤ idx g x := le_csSup ⟨g.m,fun _ hj => hj.1⟩ ⟨le_rfl,hx⟩
  exact ite_eq_right (not_lt.mpr h)

lemma compact : compactY s.score :=
  ⟨g.x g.m,g.nod_nonneg le_rfl,fun _ hx => s.off_grid hx.le⟩

lemma finite_integral (f : ℝ → ℝ) {j : ℕ} (hj : j ≤ g.m)
    (hi : ∀ i < j, IntervalIntegrable (fun x => f (s.score.y x)) volume (g.x i) (g.x (i+1))) :
    (∫ x in (0:ℝ)..g.x j, f (s.score.y x)) =
      ∑ i ∈ Finset.range j, g.width i (i+1) * f (s.y i) := by
  have eq := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [g.start] at eq
  rw [← eq]
  apply Finset.sum_congr rfl
  intro i h
  have h' := (Finset.mem_range.mp h).trans_le hj
  have e : EqOn (fun x => f (s.score.y x)) (fun _ => f (s.y i)) (uIoo (g.x i) (g.x (i+1))) := by
    rw [uIoo_of_le (g.nod_le h' (Nat.le_succ i))]
    exact fun _ hx => congrArg f (s.on_cell h' ⟨hx.1.le,hx.2⟩)
  rw [intervalIntegral.integral_congr_uIoo e,intervalIntegral.integral_const,smul_eq_mul]
  rfl

lemma total_integral (f : ℝ → ℝ) (h0 : f 0 = 0)
    (hi : IntegrableOn (fun x => f (s.score.y x)) (Ioi 0)) :
    (∫ x in Ioi (0:ℝ), f (s.score.y x)) =
      ∑ i ∈ Finset.range g.m, g.width i (i+1) * f (s.y i) := by
  rw [← intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi (g.nod_nonneg le_rfl))),
    setIntegral_eq_zero_of_forall_eq_zero (t := Ioi (g.x g.m)) (f := fun x => f (s.score.y x))
      (fun x hx => by rw [s.off_grid (mem_Ioi.mp hx).le,h0]),add_zero]
  exact s.finite_integral f le_rfl (fun i h =>
    int_between hi (g.nod_nonneg h.le) (g.nod_le h (Nat.le_succ i)))

lemma nodeP_eq {j : ℕ} (hj : j ≤ g.m) :
    nodeP s.score (g.x j) = ∑ i ∈ Finset.range j, g.width i (i+1)*(1-s.y i) := by
  have hi (i : ℕ) (h : i < j) :=
    int_y s.score (g.nod_nonneg (h.le.trans hj)) (g.nod_le (h.trans_le hj) (Nat.le_succ i))
  have h := s.finite_integral (fun y => 1-y) hj (fun i h =>
    intervalIntegrable_const.sub (hi i h))
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (int_y s.score le_rfl (g.nod_nonneg hj)),intervalIntegral.integral_const,
    smul_eq_mul,sub_zero,mul_one] at h
  exact h

lemma intercept_eq : interceptInt s.score s.B =
    ∑ i ∈ Finset.range g.m, g.width i (i+1)*intercept s.B (s.y i) :=
  s.total_integral (intercept s.B) (by simp [intercept,psi])
    (intercept_int s.score s.compact s.hB)

lemma tau_eq (d v : ℝ) : tau s.score d v =
    2*(1-s.cost*s.a-∑ i ∈ Finset.range g.m, g.width i (i+1)*momentFn d v (s.y i)) := by
  rw [tau,s.total_integral (momentFn d v) (by simp [momentFn])
    (moment_integrable s.score s.compact d v)]
  rfl

end StepScore
end Sharp.FO.Big
