module

public import ProphetSecretary.Proofs.IID.ScreenMarks
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal Sharp.Cloud

namespace Sharp.IID

open Restricted

namespace Ranked

theorem ratio_le_one (I : Ranked) : I.ratio ≤ 1 :=
  (div_le_one I.prophet_pos).mpr (V_le_P I.input)

theorem ratio_nonneg (I : Ranked) : 0 ≤ I.ratio :=
  div_nonneg (I.hd.trans (d_le_V I.input)) I.prophet_pos.le

theorem exists_ranked : Nonempty Ranked :=
  ⟨⟨0, 1, fun _ => 1, le_rfl, zero_lt_one, measurable_const,
    fun _ _ _ _ _ => le_rfl, ae_of_all _ (fun _ => zero_lt_one),
    integrableOn_const (by simp [Real.volume_Ioo])⟩⟩

end Ranked

/-- If no stream mark beats the constant, taking it guarantees ratio one.
Otherwise the surviving marks admit a decreasing rank representation. -/
theorem ranked_comparison {d : ℝ} {ν : Law} (h : poissonInput d ν)
    (hp : 0 < (restricted d ν).P) :
    ∃ I : Ranked, I.ratio ≤ (restricted d ν).V / (restricted d ν).P := by
  let : IsFiniteMeasure ν := ⟨h.2.2.1⟩
  rcases eq_or_ne (ν (Ioi d)) 0 with hz | hz
  · obtain ⟨I⟩ := Ranked.exists_ranked
    refine ⟨I,I.ratio_le_one.trans ((one_le_div hp).mpr ?_)⟩
    rw [prophet_zero h.1 hz]
    exact d_le_V h
  · have hm : 0 < ν.restrict (Ioi d) univ := by
      rw [Measure.restrict_apply_univ]
      exact pos_of_ne_zero hz
    obtain ⟨I,hd,hν⟩ := Tail.representation _ h.1 hm
      (ae_restrict_mem measurableSet_Ioi) h.2.2.2.2.restrict
    refine ⟨I,?_⟩
    rw [Ranked.ratio, Ranked.game, hd, hν, reduce_P h]
    exact div_le_div_of_nonneg_right (reduce_V h) hp.le

theorem reduce_inf_poisson : CP = infRates univ := by
  unfold CP infRates
  obtain ⟨I⟩ := Ranked.exists_ranked
  apply le_antisymm
  · refine le_csInf ⟨I.ratio,I,mem_univ _,rfl⟩ ?_
    rintro _ ⟨J,_,rfl⟩
    refine csInf_le ⟨0,?_⟩ ⟨J.d,J.ν,J.input,J.prophet_pos,rfl⟩
    rintro _ ⟨d,ν,h,hp,rfl⟩
    let : IsFiniteMeasure ν := ⟨h.2.2.1⟩
    exact div_nonneg (h.1.trans (d_le_V h)) hp.le
  · refine le_csInf ⟨I.ratio,I.d,I.ν,I.input,I.prophet_pos,rfl⟩ ?_
    rintro _ ⟨d,ν,h,hp,rfl⟩
    obtain ⟨J,hJ⟩ := ranked_comparison h hp
    refine le_trans ?_ hJ
    refine csInf_le ⟨0,?_⟩ ⟨J,mem_univ _,rfl⟩
    rintro _ ⟨K,_,rfl⟩
    exact K.ratio_nonneg

end Sharp.IID
