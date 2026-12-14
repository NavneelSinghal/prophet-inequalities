module

public import ProphetSecretary.Proofs.Fixed.DiscreteValue
public import ProphetSecretary.Proofs.Fixed.LogExistence
public import ProphetSecretary.Proofs.Games.WindowLaw
public import ProphetSecretary.Proofs.Games.WindowOnline
public import ProphetSecretary.Proofs.Games.FirstFormula
public import ProphetSecretary.Proofs.Games.FirstFinite
public import ProphetSecretary.Proofs.Prices.DensityValue
import all ProphetSecretary.Proofs.Prices.CrossingsApprox
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed.Discrete
open Game PS Prices
variable {E : Normal} {x : ℝ} {i n : ℕ}

open Prices.Area

theorem unit (h : E.valid) (hn : 1 ≤ n) : (row E n).G.finiteUnit :=
  ⟨⟨⟨_,row_bound h hn⟩,h.1.1.2.1,by rfl⟩,h.2.1,
    Crossings.finite_count (row_bound h hn) (row_finite E n) rfl⟩

theorem labels (h : E.valid) (hn : 1 ≤ n) (i : ℕ) (hi : i ∈ (row E n).ordinary.active) :
    (row E n).pᵢ i ∈ Ioo 0 1 ∧ ∀ᵐ y ∂(row E n).G.law i, y = 0 ∨ E.d < y := by
  obtain ⟨hs,hm,_⟩ := Crossings.approx_basic h hn
  obtain ⟨i,hii,rfl⟩ := hi.1.resolve_left (fun he => hi.2 (congrArg Nat.succ he))
  refine ⟨⟨hii.2,hs.success_lt i hii.1⟩,?_⟩
  rw [row_law]
  exact (hm i hii.1).mono fun _ hy => hy.imp_right ((d_lt h).trans_le ·)

theorem law (h : E.valid) (hn : 1 ≤ n) :
    (row E n).ordinary.sample.map (row E n).O = E.ordinary.sample.map E.O :=
  (row_value h hn).2.2.2.trans (Approx.maximum_eq h _ hn)

theorem rate (h : E.valid) (hn : 1 ≤ n) : (row E n).rate = E.rate := by
  have he (N : Normal) : N.q = (N.ordinary.sample.map N.O).real {0} := by
    rw [map_measureReal_apply (show Measurable N.O from N.ordinary.measurable_M) (measurableSet_singleton _)]
    rfl
  rw [Normal.rate,Normal.rate,he,he E,law h hn]

theorem B_lt (h : E.valid) (hn : 1 ≤ n) (hv : E.d < (approx E n).V) :
    E.d < (row E n).B (row E n).ordinary.active 1 := by
  let L := row E n
  let S := L.ordinary.active
  have hS : S ⊆ L.G.active := fun _ hi => hi.1
  have hf : S.Finite := (row_finite E n).subset hS
  have ht : (1:ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one,le_rfl⟩
  have hu : L.G.finiteUnit := unit h hn
  have hd : 0 ≤ L.d := (d_pos h).le
  have hν : ∀ᵐ y ∂L.G.ν, L.d ≤ y := by rw [show L.G.ν = 0 from rfl]; simp
  have hl : ∀ i ∈ S, L.pᵢ i < 1 ∧ ∀ᵐ y ∂L.G.law i, y = 0 ∨ L.d ≤ y :=
    fun i hi => ⟨(labels h hn i hi).1.2, (labels h hn i hi).2.mono
      fun _ hy => hy.imp_right (fun hy => hy.le)⟩
  have he : L.G.subset S 1 = L.ordinary := by
    simp [Game.subset,inter_eq_right.mpr hS]; rfl
  have hg := (First.generating_bounds hu hS ht hl (right_mem_Icc.mpr zero_le_one)).1
  by_contra! hle
  have hb : L.B S 1 ≤ L.d := hle
  have hf' := First.finite_optimal hu hd hν
    (fun _ hT _ ht hl => First.formula hu hT ht hd hν hl) S hS 1 ht hl hf hb
  have hm := First.formula hu hS ht hd hν hl
  have hh : (L.G.subset S 1).V ≤ L.d := hf'.trans (sub_nonpos.mp
    (hm.le.trans (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (zero_le_one.trans hg))
      (sub_nonpos.mpr hb))))
  rw [he] at hh
  exact hv.not_ge ((row_value h hn).2.2.1.symm.le.trans hh)


end Sharp.Fixed.Discrete
