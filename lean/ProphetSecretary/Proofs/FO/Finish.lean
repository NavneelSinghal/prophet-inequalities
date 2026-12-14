module

public import ProphetSecretary.Proofs.FO.Lower
public import ProphetSecretary.Proofs.FO.Smoothing
public import ProphetSecretary.Proofs.FO.Sharpness

/-! Free-order theorem from the two clock estimates, free-order.tex:113,
586–666 and 1762–1878. The estimates are hypotheses so that the reduction
can be checked independently of their numerical certificates. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology

namespace Sharp.FO.Finish

theorem sharp_free_order_of_bounds
    (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034) (hJ : J root = 1)
    (hs : ∀ {n : ℕ} (X : Family n), Regular X → ∀ a : Fin n → ℝ, Speeds a → q a ≤ 0.01 →
      (∑ i, a i * (load X root a i - 1) / (1 - 1.45*a i)) < -0.0001*q a)
    (hb : ∀ {n : ℕ} (X : Family n), Regular X → ∀ a : Fin n → ℝ, Speeds a → 0.01 ≤ q a →
      ∀ k : Fin n, (∀ i, a i ≤ a k) → a k ≤ 0.802 →
      ∃ B ∈ Icc (2*a k) 12, (1+B)*a k*(load X root a k-1) +
        (∑ i ∈ Finset.univ.erase k, (1+2*a i)*a i*(load X root a i-1)) < -0.000004) :
    (∀ (n : ℕ) (X : Family n), Valid X →
      root + 3 / (10^8 * (n:ℝ)) ≤ freeOrder X / prophet X) ∧
    freeConstant = iidConstant ∧ iidConstant = root := by
  have hl (n : ℕ) (X : Family n) (hX : Valid X) :
      root + 3 / (10^8 * (n:ℝ)) ≤ freeOrder X / prophet X :=
    general_lower hX hg (fun Y hY => regular_lower hY hg (hs Y hY) (hb Y hY))
  refine ⟨hl,?_⟩
  have hh : root ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hg.1],by linarith [hg.2]⟩
  have hp := div_pos (Extreme.B_pos hh) hh.1
  obtain ⟨n,hn,hp'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((Extreme.prophet_limit hh).eventually (lt_mem_nhds hp))).exists
  let X : Family n := fun _ => Extreme.exampleLaw root n
  have hX : Valid X := ⟨hn, fun _ => Extreme.example_offer hh hn, hp'⟩
  have hmin {m : ℕ} (Y : Family m) (hY : Valid Y) :
      root ≤ freeOrder Y / prophet Y :=
    (le_add_of_nonneg_right (by positivity)).trans (hl m Y hY)
  have hlo : root ≤ freeConstant := by
    refine le_csInf ⟨_,n,X,hX,rfl⟩ ?_
    rintro _ ⟨m,Y,hY,rfl⟩
    exact hmin Y hY
  have hmid : freeConstant ≤ iidConstant := by
    refine le_csInf ⟨_,n,X,hX,fun _ _ => rfl,rfl⟩ ?_
    rintro _ ⟨m,Y,hY,_,rfl⟩
    refine csInf_le ⟨root,?_⟩ ⟨m,Y,hY,rfl⟩
    rintro _ ⟨k,Z,hZ,rfl⟩
    exact hmin Z hZ
  have hhi := Extreme.iid_le_root hg hJ
  exact ⟨le_antisymm hmid (hhi.trans hlo),le_antisymm hhi (hlo.trans hmid)⟩

end Sharp.FO.Finish
