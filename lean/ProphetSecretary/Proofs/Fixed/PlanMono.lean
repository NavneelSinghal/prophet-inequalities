module

public import ProphetSecretary.Proofs.Fixed.LogPlanValues
public import ProphetSecretary.Proofs.Fixed.LossBasic
public import ProphetSecretary.Proofs.Games.Slope

/-! The stream schedule is increasing by the time-dilation argument in
at.tex. At zero remaining time the pending label still pays its face value. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology

namespace Sharp.Fixed

theorem plan_mono {F : Reduction} (h : F.base) (ν : Law) (hν : F.referenceLaw ν) :
    MonotoneOn F.plan.U (Icc 0 1) := by
  obtain ⟨A,hA⟩ := hν.2.2.1
  let B := max F.d A
  have hd : F.d ∈ Icc 0 B := ⟨(Loss.d_pos h).le,le_max_left _ _⟩
  have hm : positiveMarks ν B := ⟨hν.1,hA.mono fun _ hy =>
    ⟨(Loss.d_pos h).trans_le hy.1,hy.2.trans (le_max_right _ _)⟩⟩
  let R := restricted F.d ν 1
  have hb : R.bounded B := PS.Restricted.bounded hd hν.1
    (hm.2.mono fun _ hx => ⟨hx.1.le,hx.2⟩) zero_le_one
  have hs := PS.Time.strict hb zero_lt_one rfl {0} (Subset.refl _)
  have he (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : F.d+F.G*F.plan.U s = R.v {0} s := by
    rcases hs.1.eq_or_lt with h0|h0
    · subst s
      rw [hν.2.2.2.2.1,mul_zero,add_zero]
      have hp := LogPlan.pending_slots hd (ν:=0) ⟨by simp,by simp⟩ (m:=1) le_rfl 0
      simpa [R,Game.v,Game.subset,restricted,LogPlan.bg,Game.slots,IID.Finite.U] using hp.symm
    · exact (hν.2.2.2.2.2.2 s ⟨h0,hs.2⟩).1
  intro s h₁ t h₂ hst
  apply le_of_mul_le_mul_left _ (Loss.scale_pos h)
  apply le_of_add_le_add_left (a := F.d)
  rw [he s h₁,he t h₂]
  rcases hst.eq_or_lt with hst|hst
  · exact hst ▸ le_rfl
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨h₁.1.trans_lt hst,h₂.2⟩
  rcases h₁.1.eq_or_lt with h0|h0
  · subst s
    have hc := (LogPlan.cont hd hm {0} 0 (left_mem_Icc.mpr zero_le_one)).mono
      (show Ioi (0:ℝ) ∩ Iio t ⊆ Icc (0:ℝ) 1 from
        fun _ hx => ⟨le_of_lt hx.1,(le_of_lt hx.2).trans h₂.2⟩)
    have : (𝓝[Ioi (0:ℝ) ∩ Iio t] 0).NeBot := by
      rw [Ioi_inter_Iio,← mem_closure_iff_nhdsWithin_neBot,closure_Ioo hst.ne]
      exact ⟨le_rfl,hst.le⟩
    apply le_of_tendsto hc.tendsto
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hs ⟨hx.1,(le_of_lt hx.2).trans h₂.2⟩ ht hx.2).le
  · exact (hs ⟨h0,h₁.2⟩ ht hst).le

end Sharp.Fixed
