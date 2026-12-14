module

public import ProphetSecretary.Proofs.Games.FloorConflict
public import ProphetSecretary.Proofs.Games.FloorDummy
public import ProphetSecretary.Proofs.Games.FloorSpare
public import ProphetSecretary.Proofs.Games.FloorAccurate

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

theorem positive (hu : Universal) (hpos : 0 < c) (hc1 : c < 1)
    (cal : ∀ F : Game, F.Extremal → F.calibrated)
    (means : ∀ F : Game, F.CompactGame → Small.Means F)
    (h : G.CompactGame) : ∃ b > (0:ℝ), ∀ᵐ w ∂G.sample, b ≤ G.M w := by
  have main (F : Game) (hf : F.CompactGame) (hd : Spare F) :
      ∃ b > (0:ℝ), ∀ᵐ w ∂F.sample, b ≤ F.M w := by
    by_contra hn
    have hc := cal F hf.1
    have hm := means F hf
    have hnf := no_floor hf.1 hn
    obtain ⟨d,h0,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (accurate_eventually hf hc hm hc1)
    obtain ⟨j,hj,b,hb,hb'⟩ := low_support hf.1 hc hnf (lt_min (half_pos h0) hpos)
    exact conflict hu hf hc hm hd hpos hnf ⟨hb.1,hb.2.trans (min_le_right _ _)⟩
      (hs ⟨hb.1,(hb.2.trans (min_le_left _ _)).trans_lt (half_lt_self h0)⟩) hj hb'
  rcases G.active.finite_or_infinite with hf|hi
  · obtain ⟨D,hD,he,hs,i,hi,ha⟩ := dummy h hf
    obtain ⟨b,hb,hm⟩ := main D hD ⟨i,hi,by
      rw [ha]; linarith only [(Small.alpha_le hD.1.1 0).1]⟩
    rw [hs] at hm
    exact ⟨b,hb,by filter_upwards [he,hm] with w hw hd; exact hw ▸ hd⟩
  · have hp : 0 < G.α 0 := (sub_pos.mpr hc1).trans_le (alpha_lower h.1 (cal G h.1) _)
    obtain ⟨i,hg,he⟩ := spare_infinite h.1 (means G h) hi
      (show 0 < 0.00001 * G.α 0 by positivity)
    exact main G h ⟨i,hg,by linarith only [he]⟩

end Sharp.PS.Floor
