module

public import ProphetSecretary.Proofs.IID.MiddleCellDerivArc
public import ProphetSecretary.Proofs.IID.MiddleCellDerivRead

/-! Identification and enclosure of the canonical surplus and its first
two derivatives on an open neighborhood supplied by a rate cell. -/

@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Sharp.IID.Middle.Cell
open Expr Model Output

variable {s : ℝ} {n : ℕ}

private theorem first_mem {X : Box (n+n)} {x : Vec (n+n)} (hx : Mem X x) :
    Mem (primal X) (primal x) := fun i => hx (i.castAdd n)

private theorem first_range {X : Box (n+n)} {x : Vec (n+n)} (hx : Mem X x)
    (i j : Fin n) (hr : ∀ z, Mem X z → primal z i < 1 ∧ 0 < primal z j) :
    ∀ z, Mem (primal X) z → z i < 1 ∧ 0 < z j := by
  intro z hz
  have hm : Mem X (Fin.append z (tangent x)) := by
    intro k
    refine Fin.addCases (fun r => ?_) (fun r => ?_) k
    · rw [Fin.append_left]
      exact hz r
    · rw [Fin.append_right]
      exact hx (Fin.natAdd n r)
  simpa only [primal_append] using hr _ hm

theorem single_bound {U : Box 8} {V : Box 14} {x : ℝ → ℝ → Vec 8} {y : ℝ → ℝ → Vec 14}
    (hu : ∀ x, Mem U x → x 1 < 1 ∧ 0 < x 2)
    (hv : ∀ y, Mem V y → y 1 < 1 ∧ 0 < y 2)
    (hf : ∀ᶠ l in 𝓝 s, SinglePair l (x l) (y l) ∧
      (∀ t ∈ Icc (0:ℝ) 1, Mem U (x l t)) ∧ ∀ t ∈ Icc (0:ℝ) 1, Mem V (y l t))
    {L : Q} {Y : Box 14} (hl : L.Holds s) (hp : 0 < s) (hy : Mem Y (y s 1))
    (ho : ok L (Y 1) (Y 2) = true) :
    HasDerivAt canonical (deriv canonical s) s ∧
    (read1 boxOps L Y).v.Holds (canonical s) ∧
    (read1 boxOps L Y).d.Holds (deriv canonical s) := by
  have hk := (hv _ (hf.self_of_nhds.2.2 1 (right_mem_Icc.mpr zero_le_one))).2
  have hx : 0 < χ s (y s 1 1) (y s 1 2) := (exp_pos _).trans (m_lt_χ hp hk)
  have he : canonical =ᶠ[𝓝 s] (fun l => surplus l (y l 1 1) (y l 1 2) (y l 1 3)) :=
    hf.mono fun _ h => h.1.pair.eq
  have hd := (read1_deriv (z := fun l => y l 1) (single_arcs hu hv hf) hk.ne'
    hx.ne').congr_of_eventuallyEq he
  have hc := read1_holds hl hy ho
  exact ⟨hd.deriv.symm ▸ hd,he.eq_of_nhds.symm ▸ hc.1,hd.deriv.symm ▸ hc.2.1⟩

section Double
variable {U : Box 16} {V : Box 28} {x : ℝ → ℝ → Vec 16} {y : ℝ → ℝ → Vec 28}
    (hu : ∀ x, Mem U x → x 1 < 1 ∧ 0 < x 2)
    (hv : ∀ y, Mem V y → y 1 < 1 ∧ 0 < y 2)
    (hf : ∀ᶠ l in 𝓝 s, DoublePair l (x l) (y l) ∧
      (∀ t ∈ Icc (0:ℝ) 1, Mem U (x l t)) ∧ ∀ t ∈ Icc (0:ℝ) 1, Mem V (y l t))

include hu hv hf

private theorem derivatives (hp : 0 < s) :
    HasDerivAt canonical (read2 realOps s (y s 1)).d s ∧
    HasDerivAt (fun l => (read2 realOps l (y l 1)).d) (read2 realOps s (y s 1)).dd s := by
  have hx := hf.self_of_nhds.2.1 1 (right_mem_Icc.mpr zero_le_one)
  have hy := hf.self_of_nhds.2.2 1 (right_mem_Icc.mpr zero_le_one)
  have hk := (hv _ hy).2
  have hc : 0 < χ s (y s 1 1) (y s 1 2) := (exp_pos _).trans (m_lt_χ hp hk)
  have h₁ := single_arcs (s := s)
    (x := fun l t => primal (n := 8) (x l t)) (y := fun l t => primal (n := 14) (y l t))
    (first_range (n := 8) hx 1 2 hu) (first_range (n := 14) hy 1 2 hv)
    (hf.mono fun _ h => ⟨h.1.toSingle,fun t ht => first_mem (h.2.1 t ht),
      fun t ht => first_mem (h.2.2 t ht)⟩)
  have hd := read2_deriv (z := fun l => y l 1) h₁ (double_arcs hu hv hf) hk.ne' hc.ne'
  exact ⟨hd.1.congr_of_eventuallyEq (hf.mono fun _ h => h.1.pair.eq),hd.2⟩

theorem double_bound {L : Q} {Y : Box 28} (hl : L.Holds s) (hp : 0 < s)
    (hy : Mem Y (y s 1)) (ho : ok L (Y 1) (Y 2) = true) :
    HasDerivAt canonical (deriv canonical s) s ∧
    HasDerivAt (deriv canonical) (deriv (deriv canonical) s) s ∧
    Covers (read2 boxOps L Y) ⟨canonical s,deriv canonical s,deriv (deriv canonical) s⟩ := by
  obtain ⟨hd,he⟩ := derivatives hu hv hf hp
  have hg : deriv canonical =ᶠ[𝓝 s] (fun l => (read2 realOps l (y l 1)).d) := by
    filter_upwards [hf.eventually_nhds, lt_mem_nhds hp] with l hl hp'
    exact (derivatives hu hv hl hp').1.deriv
  have hh := he.congr_of_eventuallyEq hg
  refine ⟨hd.deriv.symm ▸ hd,hh.deriv.symm ▸ hh,?_⟩
  rw [hd.deriv,hh.deriv,hf.self_of_nhds.1.pair.eq]
  exact read2_holds hl hy ho

end Double
end Sharp.IID.Middle.Cell
