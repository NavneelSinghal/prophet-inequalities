module

public import ProphetSecretary.Proofs.Windows.StripFine
public import ProphetSecretary.Proofs.Windows.StripAreaSweep
public import ProphetSecretary.Proofs.Windows.StripChi
public import ProphetSecretary.Proofs.Windows.StripAssemble
import Mathlib.Tactic.Linarith

/-! Composition of the profile tests. The same two polygons and
coarse-grid choices may serve several probability intervals. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Sharp.Windows.Strip
open Exact StripDP StripChord

structure Tables where
  lower : ℕ → ℤ
  upper : ℕ → ℤ
  ends : ℕ → ℕ × ℕ
  cum : ℕ → ℤ
  early : ℕ → ℤ
  L : ℕ → ℤ
  U : ℕ → ℤ
  reasons : ℕ → Witness

def Tables.check (d : Tables) (g : ℚ) (v : Vertices) (cs : List Split) :=
  coarseOK g v cs d.lower d.upper d.ends &&
  fineOK d.upper d.U && decide ((d.L 4000:ℚ)/S ≤ g) &&
  sweepOK d.lower d.upper d.cum d.L d.early d.reasons

structure Tables.OnGrid (d : Tables) (a : Test) : Prop where
  size : a.m = 4000
  l : WeightsMesh.Affine a a.p.L
  u : WeightsMesh.Affine a a.p.U
  left : ∀ i ≤ 4000, a.p.L (a.t i) = (d.L i:ℝ)/S
  right : ∀ i ≤ 4000, a.p.U (a.t i) = (d.U i:ℝ)/S

def Discount (a : Test) :=
  (a.star = 0 ∧ ∀ᵐ v ∂uniform, a.p.χ v ≤ 0) ∨
    ∃ (lo hi c D : ℝ) (f H : Fn), Chi.Checks a lo hi c D f H ∧ lo ∈ Icc 0 hi ∧
      hi ∈ unit ∧ 0 < ζ a.p.U 1 hi 0 ∧ Star.theta a.p.U lo ≤ a.star ∧
      a.star ≤ Star.theta a.p.L hi

variable {d : Tables} {g : ℚ} {v : Vertices} {r : Row} {a : Test} {n : ℕ}
    {A : System n} {q β : ℝ}

theorem Tables.between (h : d.check g v r.path = true) (hgrid : d.OnGrid a)
    (hu : Covers g v) (hg : (g:ℝ) = reward r.base) (hav : a.valid)
    (ha : A.base) (ht : 1 < A.time 1) (hm : r.matches A.F A.g q β)
    (he : ∀ j ∈ Ioc (0:ℕ) 4000, (d.early j:ℝ)/S ≤ A.F ((j:ℝ)/4000)) :
    a.p.between a.g A.F := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,hf⟩,hl⟩,hs⟩ := h
  have heq : A.g = (g:ℝ) := hm.1.symm.trans hg.symm
  have hi : Inputs A g := by
    refine ⟨ha,ht,heq,?_⟩
    rw [← hm.1]
    unfold reward
    split <;> norm_num
  have coarse := coarse_sound hi hu hm.2.2.2 hc
  have hlast : (d.L 4000:ℝ)/S ≤ A.g := by
    rw [heq]
    have hh := (Rat.cast_le (K := ℝ)).mpr hl
    push_cast at hh
    exact hh
  have lower := sweep_sound coarse hlast he hs
  intro x hx
  exact ⟨(hav.2.2.2.2.2.2.2.2.2.1 x hx).1,
    lower.mesh hgrid.size hgrid.l hgrid.left x hx,
    coarse.upper_mesh hf hgrid.size hgrid.u hgrid.right x hx⟩

theorem Discount.kernel (h : Discount a) (ha : A.base) (hav : a.valid) (hg : a.g = A.g)
    (hb : a.p.between a.g A.F) (hq : q ∈ Icc a.q₀ a.q₁) : KernelBound a A.F := by
  rcases h with ⟨hz,hχ⟩|⟨lo,hi,c,D,f,H,hc,h₀,h₁,hz,hl,hr⟩
  · exact (Chi.covers_zero hb hq hz hχ).2.2
  have hh := hav.2.2.2.2
  have ht : a.star ∈ unit := ⟨hh.1.1,hh.1.2.trans (hh.2.1.2.trans hh.2.2.1)⟩
  exact (hc.covers ha (hg ▸ hav.2.2.2.1) (hg ▸ hb) hg hq ht h₀ h₁ hz hl hr).2.2

end Sharp.Windows.Strip
