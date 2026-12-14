module

public import ProphetSecretary.Proofs.Games.NormalAtom

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Normalize
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

variable {d a : ℝ}

theorem ordinary_gap (h : Ready G d) (ha : ∀ x ∈ levels G, a ≤ x) :
    ∀ᵐ w ∂(ordinary G).sample, (ordinary G).M w = 0 ∨ a ≤ (ordinary G).M w := by
  have hb : (ordinary G).bounded G.V := bounded_without h.bound 1
  have he : ∀ᵐ w ∂(ordinary G).sample, ∀ e ∈ (ordinary G).events w,
      0 < amount e → a ≤ amount e := by
    refine amounts_ae (p:=fun x => 0 < x → a ≤ x) hb (fun he => (lt_irrefl _ he).elim) ?_ ?_
    · intro k hk
      exact (Cal.support_ae (G.law k)).mono fun x hx hp =>
        ha x ⟨hp,k+1,Or.inr ⟨k,hk,rfl⟩,hx⟩
    · exact (Cal.support_ae G.ν).mono fun x hx hp => ha x ⟨hp,0,Or.inl rfl,hx⟩
  filter_upwards [he,amounts_bounded hb] with w hw hu
  by_cases hl : a ≤ (ordinary G).M w
  · exact Or.inr hl
  · refine Or.inl (le_antisymm (M_le_of_forall le_rfl ?_) (M_nonneg _ _))
    exact fun e he => le_of_not_gt fun hp =>
      hl ((hw e he hp).trans (Cut.mem_event_le hu hb.1 he))

theorem excess_linear (h : Ready G d) (ha : ∀ x ∈ levels G, a ≤ x)
    (he : (ordinary G).sample.map (ordinary G).M = G.sample.map (G.rivals 1))
    (hx : x ∈ Icc 0 a) :
    G.excess 1 x = prob G.sample (fun w => G.rivals 1 w = 0) * x := by
  have hd : ∀ᵐ w ∂G.sample, G.rivals 1 w = 0 ∨ a ≤ G.rivals 1 w := by
    have hu : ∀ᵐ y ∂(ordinary G).sample.map (ordinary G).M, y = 0 ∨ a ≤ y :=
      (ae_map_iff (ordinary G).measurable_M.aemeasurable
        ((measurableSet_singleton (0:ℝ)).union measurableSet_Ici)).mpr (ordinary_gap h ha)
    rw [he] at hu
    exact ae_of_ae_map (Prophet.rivals_meas G 0).aemeasurable hu
  have hs : MeasurableSet {w | G.rivals 1 w = 0} :=
    measurableSet_eq_fun (Prophet.rivals_meas G 0) measurable_const
  rw [excess,prob,← smul_eq_mul,← setIntegral_const,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [hd] with w hw
  by_cases hz : G.rivals 1 w = 0
  · simp [hz,pos,hx.1]
  · have hn := sub_nonpos.mpr (hx.2.trans (hw.resolve_left hz))
    simp [hz,pos,hn]


theorem collapse_P (h : Ready G d) (hd : d < a) (ha : ∀ x ∈ levels G, a ≤ x)
    (he : (ordinary G).sample.map (ordinary G).M = G.sample.map (G.rivals 1)) :
    (collapse G a).P = G.P := by
  obtain ⟨ho,hu⟩ := h.bound.2.2.1 0 h.active
  have := ho.1
  have hb := ((collapse_bound h hd).1.2.2.1 0 h.active)
  simp only [collapse,change,Function.update_self] at hb
  have ht := Prophet.change_P h.bound h.active ho hu
  rw [show G.change 0 (G.law 0) = G by simp [change]] at ht
  have hg := Prophet.change_P h.bound h.active hb.1 hb.2
  unfold collapse
  rw [hg,ht]
  congr 2
  have hi := Prophet.excess_integrable h.bound 0 ho
  have hz : G.law 0 (Iic a) ≠ ⊤ := measure_ne_top _ _
  have hr : 0 < (G.law 0).real (Iic a) := ENNReal.toReal_pos (h.near a hd).ne' hz
  have hl := atom_bounds h hd
  let q := prob G.sample (fun w => G.rivals 1 w = 0)
  have heq : (∫ x in Iic a, G.excess 1 x ∂G.law 0) = q * ∫ x in Iic a, x ∂G.law 0 := by
    rw [← integral_const_mul]
    exact integral_congr_ae (((ae_restrict_of_ae ho.2.1).and
      (ae_restrict_mem measurableSet_Iic)).mono fun _ hx => excess_linear h ha he hx)
  have hz' : Integrable (G.excess 1) (Measure.dirac (atom G a)) := integrable_dirac (by finiteness)
  change (∫ x, G.excess 1 x ∂Floor.reset (G.law 0) a (atom G a)) =
    ∫ x, G.excess 1 x ∂G.law 0
  rw [Floor.reset,integral_add_measure hi.integrableOn (hz'.smul_measure hz),
    integral_smul_measure,integral_dirac,smul_eq_mul,excess_linear h ha he ⟨hl.1.le,hl.2.1.le⟩,
    ← integral_add_compl (measurableSet_Ioi (a:=a)) hi,compl_Ioi,heq]
  change _ + (G.law 0).real (Iic a) * (q * atom G a) = _
  unfold atom
  field_simp

end Sharp.PS.Normalize
