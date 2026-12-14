module

public import ProphetSecretary.Proofs.Games.FloorData

/-! Consequences of arbitrarily small positive maxima. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor
open Game

variable {G : Game} {i : ℕ} {b : ℝ}

theorem no_floor (h : G.Extremal)
    (hn : ¬∃ b > (0:ℝ), ∀ᵐ w ∂G.sample, b ≤ G.M w) : NoFloor G := by
  obtain ⟨B,hb⟩ := h.1.1
  have := sample_prob hb
  intro b hp
  refine lt_of_le_of_ne measureReal_nonneg fun hz => hn ⟨b,hp,?_⟩
  have he : G.sample {w | G.M w ≤ b} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz.symm
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp he] with w hw
  exact (not_le.mp hw).le

theorem zero_support (h : G.Extremal) (hn : NoFloor G) (hi : i ∈ G.active) :
    supports (G.law i) 0 := by
  obtain ⟨B,hb⟩ := h.1.1
  intro ε he
  have hp := hn (ε/2) (half_pos he)
  rw [p,cdf_eq hb hi] at hp
  have hm : 0 < G.law i (Iic (ε/2)) := by
    refine pos_iff_ne_zero.mpr fun hz => ?_
    rw [measureReal_def,hz,ENNReal.toReal_zero,zero_mul] at hp
    exact lt_irrefl _ hp
  refine hm.trans_le (measure_mono_ae ?_)
  filter_upwards [(hb.2.2.1 i hi).1.2.1] with x hx hxe
  exact ⟨(sub_lt_self 0 he).trans_le hx,lt_of_le_of_lt hxe
    (by rw [zero_add]; exact half_lt_self he)⟩

theorem low_support (h : G.Extremal) (hc : G.calibrated) (hn : NoFloor G) (hb : 0 < b) :
    ∃ j ∈ G.indices, ∃ y ∈ Ioc 0 b, supports (G.marks j) y := by
  obtain ⟨B,hG⟩ := h.1.1
  let P (x : ℝ) := 0 < x → ∃ j ∈ G.indices, supports (G.marks j) x
  have ha : ∀ᵐ w ∂G.sample, ∀ e ∈ G.events w, P (amount e) := by
    refine amounts_ae hG (fun hx => (lt_irrefl _ hx).elim) ?_ ?_
    · intro i hi
      exact (Cal.support_ae (G.law i)).mono fun x hx _ => ⟨i+1,.inr ⟨i,hi,rfl⟩,hx⟩
    · exact (Cal.support_ae G.ν).mono fun x hx _ => ⟨0,.inl rfl,hx⟩
  by_contra hn'
  have hz : G.sample {w | G.M w ≤ b} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ha,hc.2.2.2.1] with w hw hu hm
    obtain ⟨e,he,hmax⟩ := hu.2.exists
    have hp := hw e he
    rw [hmax] at hp
    obtain ⟨j,hj,hx⟩ := hp hu.1
    exact hn' ⟨j,hj,G.M w,⟨hu.1,hm⟩,hx⟩
  exact (hn b hb).ne' (by simp only [p,prob,measureReal_def,hz,ENNReal.toReal_zero])

end Sharp.PS.Floor
