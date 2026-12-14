module

public import ProphetSecretary.Proofs.Games.WindowLaw
import Mathlib.Tactic.Linarith

/-! The new ordinary labels are unlikely to be positive as n grows.
For large n only original labels need the percentile estimate. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Window
open Game Prices Windows

variable {E : Normal} {n i m : ℕ} {G : Game} {B x : ℝ} {D : Fin m}

def Admissible (E : Normal) (μ : Law) : Prop :=
  Windows.h 1 ≤ μ.real (Iic 0) ∨ ∃ k ∈ E.G.active, k ≠ 0 ∧ μ = E.G.law k

structure Listed (E : Normal) {m : ℕ} (X : Family m) (D : Fin m) : Prop where
  offers : ∀ i, Offer (X i)
  bounded : ∀ i, ∃ b, ∀ᵐ x ∂X i, x ≤ b
  main : X D = E.D
  ordinary : ∀ x ≥ 0, (∏ i ∈ Finset.univ.erase D, (X i).real (Iic x)) = E.F x
  labels : ∀ i, i ≠ D → Admissible E (X i)

theorem eventually_admissible (h : E.valid) :
    ∀ᶠ n in atTop, ∀ i ∈ (approx E n).active, Admissible E ((approx E n).law i) := by
  have hh : Windows.h 1 < 1 := by norm_num [Windows.h]
  let r := E.ordinary.ν.real (Ioi 0)
  have he : Tendsto (fun n : ℕ => exp (-((n:ℝ)⁻¹*r))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp (((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const r).neg)
  filter_upwards [he.eventually (lt_mem_nhds hh),
    (Approx.tail_none_limit h).eventually (lt_mem_nhds hh),eventually_ge_atTop 1] with n he ht hn
  change ∀ i ∈ ((Approx.base E n).slots n n E.ordinary.ν).active, Admissible E
    (((Approx.base E n).slots n n E.ordinary.ν).law i)
  rintro i (hi|⟨k,hk,rfl⟩)
  · left
    rw [(slots_prefix _ _ _ _ hi).2]
    have hn' : 0 < n := hn
    have : IsFiniteMeasure ((n:ℝ≥0∞)⁻¹ • E.ordinary.ν) :=
      ⟨((Approx.positive h).smul (ENNReal.inv_lt_top.mpr (show 0 < (n : ℝ≥0∞) by exact_mod_cast hn'))).1⟩
    rw [measureReal_def,Slots.maxLaw_Iic _ le_rfl,ENNReal.toReal_ofReal (exp_pos _).le,
      measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    exact he.le
  · rw [slots_law]
    rcases hk with rfl|hk
    · left
      simp only [Approx.base,Function.update_self]
      have := (Approx.tail_offer h n).1.1
      exact ht.le.trans (measureReal_mono (singleton_subset_iff.mpr le_rfl))
    have hk' : k ≠ 0 := fun e => Approx.no_zero E (e ▸ hk.1)
    exact Or.inr ⟨k,hk.1.1,hk',Function.update_of_ne hk' _ _⟩

theorem exists_list (h : E.valid) (hn : 1 ≤ n)
    (hl : ∀ i ∈ (approx E n).active, Admissible E ((approx E n).law i)) :
    ∃ (m : ℕ) (X : Family m) (D : Fin m) (a : Fin m ↪ ℕ),
      Clocks.Realizes (full E n) X a ∧ Listed E X D := by
  let G := full E n
  let : Fintype G.active := (finite E n).fintype
  let m := Fintype.card G.active
  let e := (Fintype.equivFin G.active).symm
  let a : Fin m ↪ ℕ := e.toEmbedding.trans (Function.Embedding.subtype _)
  let X : Family m := fun i => G.law (a i)
  let D : Fin m := e.symm ⟨principal n,Or.inl rfl⟩
  have ha (i : Fin m) : a i ∈ G.active := (e i).2
  have hr : G.active = range a := by
    ext k
    exact ⟨fun hk => ⟨e.symm ⟨k,hk⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩,
      by rintro ⟨i,rfl⟩; exact ha i⟩
  have hd : a D = principal n := congrArg Subtype.val (e.apply_symm_apply _)
  have hi (i : Fin m) (hi : i ≠ D) : a i ∈ (approx E n).active :=
    (show a i = principal n ∨ _ from ha i).resolve_left (fun h => hi (a.injective (h.trans hd.symm)))
  have hb (i : Fin m) := (full_bound h hn).2.2.1 (a i) (ha i)
  refine ⟨m,X,D,a,⟨hr,fun _ => rfl,rfl⟩,fun i => (hb i).1,fun i => ⟨_,(hb i).2⟩,?_,?_,?_⟩
  · exact (congrArg G.law hd).trans (main_law E n)
  · intro x hx
    rw [← approx_cdf h hn hx]
    have hf := finite_approx E n
    refine Finset.prod_bij (fun i _ => a i)
      (fun i h => hf.mem_toFinset.mpr (hi i (Finset.mem_erase.mp h).1))
      (fun _ _ _ _ h => a.injective h) ?_ ?_
    · intro k hk
      have hk' := hf.mem_toFinset.mp hk
      obtain ⟨i,rfl⟩ := (show k ∈ range a from hr ▸ (show k ∈ G.active from Or.inr hk'))
      refine ⟨i,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,rfl⟩
      rintro rfl
      exact fresh E n (hd ▸ hk')
    · intro i h
      exact congrArg (fun μ : Law => μ.real (Iic x)) (other_law (hi i (Finset.mem_erase.mp h).1))
  · intro i h
    change Admissible E ((full E n).law (a i))
    rw [other_law (hi i h)]
    exact hl _ (hi i h)

end Sharp.PS.Window
