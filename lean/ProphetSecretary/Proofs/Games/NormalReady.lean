module

public import ProphetSecretary.Proofs.Games.NormalFirst
public import ProphetSecretary.Proofs.Games.NormalUnitsLaw
public import ProphetSecretary.Proofs.Games.NormalUnitsFinite
public import ProphetSecretary.Proofs.Games.NormalUnitsLimit

/-! Move the distinguished label to index zero and normalize the
running reward to one. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Normalize
open Game

private theorem regular_of_count {G : Game} {B : ℝ} (h : G.Enlarged) (hJ : 0 < G.J)
    (hb : G.bounded B) (hf : G.finiteCount) : Flow.regular G B := by
  have hz : ∀ᵐ x ∂G.ν, x ≠ 0 := by simpa [ae_iff] using h.2.2
  have hν : ∀ᵐ x ∂G.ν, x ∈ Ioc 0 B := by
    filter_upwards [hb.2.2.2.1,hz] with x hx hx'
    exact ⟨hx.1.lt_of_ne hx'.symm,hx.2⟩
  have he : G.ν univ = G.ν (Ioi 0) := by
    apply measure_congr
    filter_upwards [hν] with x hx
    exact ⟨fun _ => hx.1,fun _ => trivial⟩
  exact ⟨hb,h.2.1,hJ,he.trans_lt ((stream_le_intensity G _).trans_lt hf),hν⟩

theorem ready {G : Game} (h : G.CompactGame)
    (hp : ∃ b > (0:ℝ), ∀ᵐ w ∂G.sample, b ≤ G.M w) (hc : G.calibrated)
    (hr : ∀ j ∈ G.indices, ∀ x > 0, 0 < G.R 0 x ∧ G.R 0 x ≤ G.R j x)
    (hpos : 0 < c) : ∃ (F : Game) (d : ℝ), Ready F d ∧
      ∀ n, G.underCount n → F.underCount n := by
  obtain ⟨he,_,hV,_,hb,_⟩ := h
  obtain ⟨hcnt,i,hi,d,hd,hl,hn,hfail⟩ := first_label he hp hc hr hpos
  let k := G.J⁻¹
  let F := units G i k
  have hk : 0 < k := inv_pos.mpr he.2.1
  have hJ : F.J = 1 := inv_mul_cancel₀ he.2.1.ne'
  have hf : F.finiteCount := units_count hcnt hk
  have hen : F.Enlarged := units_enlarged he.1 hk
  have hfb : F.bounded (k*c) := units_bounded hb hk
  have hj : 0 < F.J := hJ.symm ▸ zero_lt_one
  have hreg := regular_of_count he.1 he.2.1 hb hcnt
  have hreg' := regular_of_count hen hj hfb hf
  have hv : F.V = k * G.V := units_V hreg hreg' hk (units_continuation hreg hreg' hk)
  have hext : F.Extremal := by
    refine ⟨hen,hj,?_⟩
    rw [hv,he.2.2,show F.P = k * G.P from units_P hb hk,mul_left_comm]
  have h0 : F.law 0 = (G.law i).map (fun x => k*x) := by simp [F,units]
  have hm : Measurable (fun x : ℝ => k*x) := measurable_const.mul measurable_id
  refine ⟨F,k*d,⟨hext,hJ,hf,?_,?_,mul_pos hk hd,?_,?_,?_⟩,fun _ hh => units_under hh⟩
  · rw [hv,hV]
    exact hfb
  · simpa [F,units] using hi
  · rw [h0]
    exact (ae_map_iff hm.aemeasurable measurableSet_Ici).mpr
      (hl.mono fun _ hx => mul_le_mul_of_nonneg_left hx hk.le)
  · intro x hx
    rw [h0,Measure.map_apply hm measurableSet_Iic,preimage_const_mul_Iic₀ _ hk]
    exact hn _ ((lt_div_iff₀' hk).mpr hx)
  · intro j hj
    have hne : Equiv.swap 0 i j ≠ i := by
      intro heq
      have hj0 : j = 0 := (Equiv.swap 0 i).injective (heq.trans (Equiv.swap_apply_left 0 i).symm)
      exact hj.2 (congrArg Nat.succ hj0)
    change 0 < (G.law (Equiv.swap 0 i j)).map (fun x => k*x) (Iic 0)
    rw [Measure.map_apply hm measurableSet_Iic,preimage_const_mul_Iic₀ _ hk,zero_div]
    exact hfail _ hj.1 hne

end Sharp.PS.Normalize
