module

public import ProphetSecretary.Proofs.Windows.Single
public import ProphetSecretary.WindowGrid

/-! The two grids and selection of a sample at least as good as the mean. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Grid
open Variation

variable {a : Test} {D : Bool} {ρ Y w z : Fn} {q t x y b c : ℝ} {i j k : ℕ}

def pointCap (a : Test) (D : Bool) (q : ℝ) (ρ : Fn) (t : ℝ) :=
  if D then (t < q → ρ t = 1) ∧ (q < t → ρ t ≤ 1-max (a.β*q) (h t))
  else ρ t ≤ 1-max q (h t)

def Good (a : Test) (D : Bool) (q : ℝ) (ρ : Fn) (i : ℕ) (x : ℝ) :=
  x ∈ Ioo (a.t i) (a.t (i+1)) ∧ pointCap a D q ρ x

def cost (a : Test) (D : Bool) (ρ Y : Fn) (t : ℝ) :=
  contributionBound a.p ρ t (Y t) -
    ind (t < if D then a.star else 0)*ρ t*K a.p a.p.L (ρ t) (Y t) -
    (∫ v in (1-ρ t)..1, a.p.Z (t*v))

def retained (a : Test) (D : Bool) (ρ Y : Fn) (i : ℕ) (x : ℝ) :=
  if D ∧ a.t (i+1) ≤ a.star then 0 else K a.p a.p.L (ρ x) (Y x)

def J (a : Test) (t b : ℝ) := ∫ v in (1-b)..1, a.p.Z (t*v)

structure Valid (a : Test) : Prop where
  valid : a.valid

structure Input (a : Test) (D : Bool) (ρ Y : Fn) (q : ℝ) : Prop extends Valid a where
  hq : q ∈ Icc a.q₀ a.q₁
  cap : caps D q a.β ρ
  meas : Measurable Y
  feas : ∀ t ∈ unit, feasible a.p a.g t (ρ t) (Y t)

lemma pick {P : ℝ → Prop} (h : x < y) (hi : IntervalIntegrable w volume x y)
    (hp : ∀ᵐ r ∂volume.restrict (Icc x y), P r) :
    ∃ r, P r ∧ (∫ t in x..y, w t) ≤ (y-x)*w r := by
  let m := (∫ t in x..y, w t)/(y-x)
  have hp' := sub_pos.mpr h
  have he : (∫ t in x..y, m - w t) = 0 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi,intervalIntegral.integral_const,
      smul_eq_mul,show (y-x)*m = _ from mul_div_cancel₀ _ hp'.ne',sub_self]
  by_contra! hno
  have hlt : ∀ᵐ r ∂volume.restrict (Icc x y), w r < m := by
    filter_upwards [hp] with r hr
    unfold m
    rw [lt_div_iff₀ hp',mul_comm]
    exact hno _ hr
  rw [intervalIntegral.integral_of_le h.le,← integral_Icc_eq_integral_Ioc] at he
  have hn : 0 ≤ᵐ[volume.restrict (Icc x y)] (fun r => m-w r) :=
    hlt.mono fun _ hr => (sub_pos.mpr hr).le
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn
    ((intervalIntegrable_iff_integrableOn_Icc_of_le h.le).mp
    ((intervalIntegrable_const (c := m)).sub hi))).mp he
  have : (ae (volume.restrict (Icc x y))).NeBot := ae_neBot.mpr (by
    intro heq
    have H := Measure.restrict_apply_univ (μ := (volume : Measure ℝ)) (Icc x y)
    rw [heq,FunLike.coe_zero,Pi.zero_apply,Real.volume_Icc] at H
    exact (ENNReal.ofReal_pos.mpr hp').ne H)
  obtain ⟨r,h₁,h₂⟩ := (hlt.and hz).exists
  exact (sub_pos.mpr h₁).ne' h₂

namespace Valid
variable (v : Valid a)
include v

lemma hm : 0 < (a.m:ℝ) := by exact_mod_cast v.valid.1
lemma hn : 0 < (a.n:ℝ) := by exact_mod_cast v.valid.2.1
lemma hg : a.g ∈ Ioo 0 1 := v.valid.2.2.1
lemma hp : a.p.valid a.g := v.valid.2.2.2.1
lemma star : ∃ k ≤ a.m, a.star = a.t k := v.valid.2.2.2.2.2.2.2.1
lemma hq₀ : a.q₀ ∈ Icc 0 a.q₁ := v.valid.2.2.2.2.2.1
lemma pmin : a.pmin ∈ Icc 0 (a.β*a.q₀) := v.valid.2.2.2.2.2.2.2.2.1
lemma L (hx : x ∈ unit) : 0 < a.p.L x :=
  v.hg.1.trans_le (v.valid.2.2.2.2.2.2.2.2.2.1 _ hx).1
lemma hlow (hi : i < a.m) : a.hlow i ∈ Icc 0 (h (a.t i)) :=
  (v.valid.2.2.2.2.2.2.2.2.2.2 i hi).1
lemma omega (hi : i < a.m) : ∃ w, ∀ x ∈ Ioo (a.t i) (a.t (i+1)), a.p.ω x = w :=
  (v.valid.2.2.2.2.2.2.2.2.2.2 i hi).2.1

lemma t_mono : StrictMono a.t := fun _ _ h => div_lt_div_of_pos_right (by exact_mod_cast h) v.hm
lemma t_end : a.t a.m = 1 := div_self v.hm.ne'
lemma u_end : a.u a.n = 1 := div_self v.hn.ne'
lemma t_unit (hi : i ≤ a.m) : a.t i ∈ unit :=
  ⟨div_nonneg (Nat.cast_nonneg _) v.hm.le,(v.t_mono.monotone hi).trans_eq v.t_end⟩
lemma u_unit (hi : i ≤ a.n) : a.u i ∈ unit :=
  ⟨div_nonneg (Nat.cast_nonneg _) v.hn.le,
    (div_le_div_of_nonneg_right (by exact_mod_cast hi) v.hn.le).trans_eq v.u_end⟩
lemma width (i : ℕ) : a.t (i+1) - a.t i = 1/a.m := by
  have hm := v.hm
  unfold Test.t
  field_simp
  simp
lemma cell (hi : i < a.m) : Icc (a.t i) (a.t (i+1)) ⊆ unit :=
  Icc_subset_Icc (v.t_unit hi.le).1 (v.t_unit hi).2
lemma interior (hi : i < a.m) (hx : Good a D q ρ i x) : x ∈ unit :=
  v.cell hi (Ioo_subset_Icc_self hx.1)

lemma star_iff (hx : x ∈ Ioo (a.t i) (a.t (i+1))) :
    x < a.star ↔ a.t (i+1) ≤ a.star := by
  obtain ⟨k,_,he⟩ := v.star
  rw [he]
  exact ⟨fun h => v.t_mono.monotone ((v.t_mono.lt_iff_lt.mp (hx.1.trans h))),
    fun h => hx.2.trans_le h⟩

lemma omega_nonneg (hx : x ∈ unit) : 0 ≤ a.p.ω x :=
  (v.hp.2.2.2.2.2.2.2.2.2.1 x hx).2.2

end Valid

lemma t_zero (a : Test) : a.t 0 = 0 := by simp [Test.t]
lemma u_zero (a : Test) : a.u 0 = 0 := by simp [Test.u]

namespace Input
variable (s : Input a D ρ Y q)
include s

lemma good_ae (hi : i < a.m) :
    ∀ᵐ x ∂volume.restrict (Icc (a.t i) (a.t (i+1))), Good a D q ρ i x := by
  have H : ∀ᵐ x ∂volume.restrict unit, pointCap a D q ρ x := by
    rw [unit,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact s.cap.2.2
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_mono (Measure.restrict_mono (Ioo_subset_Icc_self.trans (s.cell hi)) le_rfl) H]
      with x hx h
  exact ⟨hx,h⟩

lemma anti : AntitoneOn ρ unit := s.cap.1
lemma prob (hx : x ∈ unit) : ρ x ∈ unit := s.cap.2.1 hx
lemma ym (hx : x ∈ unit) : Y x ∈ unit :=
  ⟨(s.feas _ hx).1.1,(s.feas _ hx).1.2.trans hx.2⟩

lemma cost_eq (hi : i < a.m) (hx : Good a D q ρ i x) :
    cost a D ρ Y x = ρ x*retained a D ρ Y i x - J a x (ρ x) -
      ρ x*a.p.L (Y x)*(∫ r in (0:ℝ)..x, a.p.ω r * (ρ r - ρ x)) := by
  have H : (x < if D then a.star else 0) ↔ D ∧ a.t (i+1) ≤ a.star := by
    cases D with
    | false => simp [(s.interior hi hx).1.not_gt]
    | true => simpa using s.star_iff hx.1
  unfold cost contributionBound ind retained J
  simp only [H]
  split <;> ring

end Input
end Sharp.Windows.Grid
