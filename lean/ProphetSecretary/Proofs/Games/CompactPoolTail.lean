module

public import ProphetSecretary.Proofs.Games.CompactSum
public import ProphetSecretary.Proofs.Games.PoolMany

/-! Pooling preserves total intensity. Removing the first finitely many
label tails from that total gives a convergent sequence of stream tails. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Compact
open Game

variable {Γ : ℕ → Game} {N : Option ℕ} {F : Game}

private theorem pooled_intensity (G : Game) (m : ℕ) :
    (Pool.pooled G m).intensity = G.intensity := by
  simp only [intensity,Pool.pooled,add_assoc,Measure.sum_add_sum]
  congr 2
  funext i
  by_cases ha : i ∈ G.active
  · by_cases hi : m ≤ i
    · simp [ha,hi,not_lt.mpr hi]
    · simp [ha,hi,lt_of_not_ge hi]
  · simp [ha]

private theorem pooled_tail {G : Game} (h : Flow.regular G 1) (hf : G.active.Finite)
    (m : ℕ) {x : ℝ} (hx : 0 < x) :
    (Pool.pooled G m).ν.real (Ioi x) = G.count x - ∑ i ∈ Finset.range m, tail G x i := by
  have hs := (tail_sum (Pool.many h hf m).1.1 hx).tsum_eq
  have he : (Pool.pooled G m).count x = G.count x := by rw [count,pooled_intensity]; rfl
  rw [he,tsum_eq_sum (s := Finset.range m) (fun i hi => by
    simp [tail,Pool.pooled,show ¬i < m from mt Finset.mem_range.mpr hi])] at hs
  rw [← sub_sub_cancel (G.count x) ((Pool.pooled G m).ν.real (Ioi x)),← hs]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [tail,Pool.pooled,Finset.mem_range.mp hi]

theorem stream_tail (h : Limit Γ N F) (m : ℕ) :
    ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ∃ y : ℝ, (Cut.cut F m).ν.real (Ioi x) ≤ y ∧
      Tendsto (fun n => (Pool.pooled (Γ n) m).ν.real (Ioi x)) atTop (𝓝 y) := by
  filter_upwards [h.converge,ae_restrict_mem measurableSet_Ioi] with x hc hx
  refine ⟨F.count x - ∑ i ∈ Finset.range m, tail F x i,?_,?_⟩
  · have hs := tail_sum h.bounded hx
    have hl := hs.summable.sum_le_tsum (Finset.range m)
      (fun i _ => (tail_mem h.bounded x i).1)
    rw [hs.tsum_eq] at hl
    have ht : F.ν (Ioi x) ≠ ⊤ :=
      ((stream_le_intensity F _).trans_lt (h.bounded.2.2.2.2.2 x hx)).ne
    refine le_trans ?_ (le_sub_comm.mp hl)
    rw [Cut.cut,measureReal_def,Measure.restrict_apply measurableSet_Ioi]
    exact measureReal_mono inter_subset_left ht
  · refine (hc.1.sub (tendsto_finsetSum (Finset.range m) (fun i _ => hc.2 i))).congr' ?_
    exact Eventually.of_forall fun n =>
      (pooled_tail (h.rows.regular n) (h.rows.finite n) m hx).symm

theorem label_tail (h : Limit Γ N F) (m : ℕ) {i : ℕ} (hi : i ∈ (Cut.cut F m).active) :
    ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ∃ y : ℝ, ((Cut.cut F m).law i).real (Ioi x) ≤ y ∧
      Tendsto (fun n => ((Pool.pooled (Γ n) m).law i).real (Ioi x)) atTop (𝓝 y) := by
  have ha : i ∈ F.active := hi.1
  obtain ⟨k,hk⟩ := mem_iUnion.mp (h.active ▸ ha : i ∈ ⋃ n, (Γ n).active)
  filter_upwards [h.converge,ae_restrict_mem measurableSet_Ioi] with x hc hx
  refine ⟨tail F x i,?_,(hc.2 i).congr' ?_⟩
  · have := (h.bounded.2.2.1 i ha).1.1
    rw [tail,ite_eq_left ha,Cut.cut,measureReal_def,Measure.map_apply (Cut.rnd_meas m) measurableSet_Ioi]
    refine measureReal_mono ?_
    intro z hz
    change x < Cut.rnd m z at hz
    unfold Cut.rnd at hz
    split_ifs at hz
    · exact hz
    · exact ((not_lt.mpr (le_of_lt (show 0 < x from hx))) hz).elim
  · filter_upwards [eventually_ge_atTop k] with n hn
    rw [tail,ite_eq_left (show i ∈ (Γ n).active from h.rows.increasing hn hk)]
    rfl

end Sharp.PS.Compact
