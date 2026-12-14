module

public import ProphetSecretary.Proofs.Games.CalMecke
import ProphetSecretary.Proofs.Games.Truncate

/-! A stream event occurs in a unique band and, almost surely, in a
unique position of that band's batch. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.Cal
open Game

variable {G : Game} {B : ℝ}

theorem sum_hit (h : G.bounded B) :
    ∀ᵐ w ∂G.sample, ∀ P : Event → Prop,
      (∀ a ∈ G.events w, ∀ b ∈ G.events w, P a → P b → a = b) →
      streamSum w (fun e => if P e then 1 else 0) =
        if ∃ e ∈ G.events w, source e = 0 ∧ P e then 1 else 0 := by
  have hinj (k : ℕ) : ∀ᵐ w ∂G.sample, Function.Injective (w.2 k).2 := by
    have := band_finite h k
    exact (batch_marginal h k).quasiMeasurePreserving.ae
      (Cloud.batch_injective (G.ν.restrict (band k)))
  filter_upwards [Cut.cloud_band h,ae_all_iff.mpr hinj] with w hw hi P hu
  have hm (k i : ℕ) (hi : i ∈ Finset.range (w.2 k).1) :
      point ((w.2 k).2 i) ∈ G.events w :=
    Or.inr ⟨_,mem_iUnion.mpr ⟨k,i,Finset.mem_range.mp hi,rfl⟩,rfl⟩
  unfold streamSum
  split_ifs with hex
  · obtain ⟨e,he,hs,hp⟩ := hex
    rcases he with ⟨i,hi,rfl⟩ | ⟨p,hp',rfl⟩
    · exact (Nat.succ_ne_zero i hs).elim
    obtain ⟨k,i,hi',rfl⟩ := mem_iUnion.mp hp'
    have hki : i ∈ Finset.range (w.2 k).1 := Finset.mem_range.mpr hi'
    have he (l j : ℕ) (hj : j ∈ Finset.range (w.2 l).1)
        (hp' : P (point ((w.2 l).2 j))) : (w.2 l).2 j = (w.2 k).2 i := by
      have hh := hu _ (hm l j hj) _ (hm k i hki) hp' hp
      exact congrArg (fun e : Event => (e.1,amount e)) hh
    rw [tsum_eq_single k]
    · rw [Finset.sum_eq_single_of_mem i hki]
      · exact ite_eq_left hp
      · exact fun j hj hji => ite_eq_right (fun hp' => hji (hi k (he k j hj hp')))
    · intro l hl
      refine Finset.sum_eq_zero fun j hj => ite_eq_right fun hp' => ?_
      have hb := hw l _ ⟨j,Finset.mem_range.mp hj,rfl⟩
      rw [he l j hj hp'] at hb
      exact disjoint_left.mp (band_disjoint hl) hb (hw k _ ⟨i,hi',rfl⟩)
  · refine tsum_eq_zero_iff.mpr fun k => Finset.sum_eq_zero fun i hi => ?_
    exact ite_eq_right fun hp => hex ⟨_,hm k i hi,rfl,hp⟩

theorem sum_zero {w : Sample} {P : Event → Prop}
    (hz : streamSum w (fun e => if P e then 1 else 0) = 0) :
    ∀ e ∈ G.events w, source e = 0 → ¬P e := by
  rintro _ (⟨i,hi,rfl⟩|⟨p,hp,rfl⟩) hs he
  · exact Nat.succ_ne_zero i hs
  obtain ⟨k,i,hi,rfl⟩ := mem_iUnion.mp hp
  have h₀ := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le)).mp
    (tsum_eq_zero_iff.mp hz k) i (Finset.mem_range.mpr hi)
  exact one_ne_zero ((ite_eq_left he).symm.trans h₀)

end Sharp.PS.Cal
