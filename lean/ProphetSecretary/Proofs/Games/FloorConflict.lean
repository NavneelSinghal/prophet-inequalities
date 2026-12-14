module

public import ProphetSecretary.Proofs.Games.FloorWeight
public import ProphetSecretary.Proofs.Games.FloorRival
public import ProphetSecretary.Proofs.Games.FloorDeficit

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

variable {i : ℕ} {y : ℝ}

theorem gap_at (h : G.Extremal) (hc : G.calibrated) (hn : NoFloor G)
    (hj : j ∈ G.indices) (hx : 0 < x) :
    c * G.excess j x ≤ G.A j x ∧
    (supports (G.marks j) x → G.A j x = c * G.excess j x) := by
  suffices 0 ≤ G.gap j x ∧ (supports (G.marks j) x → G.gap j x = 0) from
    ⟨sub_nonneg.mp this.1,fun hs => sub_eq_zero.mp (this.2 hs)⟩
  rcases hj with rfl | ⟨i,hi,rfl⟩
  · exact ⟨(hc.2.1 x hx.le).1,(hc.2.1 x hx.le).2 hx⟩
  · obtain ⟨hl,he,_,hz⟩ := hc.1 i hi
    have hu := hz (zero_support h hn hi)
    exact ⟨hu ▸ hl x hx.le,fun hs => (he x hs).trans hu⟩

theorem rival_exists (h : G.CompactGame) (hc : G.calibrated) (hm : Small.Means G)
    (hpos : 0 < c) (hn : NoFloor G) (hb : 0 < b) (ha : Accurate G b)
    (hj : j ∈ G.indices) (hs : supports (G.marks j) b) :
    ∃ i ∈ G.indices, ∃ y ∈ Icc (b/8) (3*b/4),
      supports (G.marks i) y ∧ 0.05 * weight G i b ≤ weight G i y := by
  have hh : 0 < H G j b := by
    have hh := hn b hb
    rw [cdf h.1 hj] at hh
    exact pos_of_mul_pos_right hh (frac_nonneg _ _ _)
  have hk := h.1.2.1.trans_le (Small.J_le h.1)
  have hu := mul_pos hk hpos
  have hr : G.R j b = c * H G j b := (hc.2.2.1 j hj b hb hs).2
  have hd := ha G (self_low h hm hb) j hj b ⟨hb,le_rfl⟩
  rw [hr,(gap_at h.1 hc hn hj hb).2 hs] at hd
  have hel : G.excess j b ≥ 0.49 * b * H G j b := by
    apply le_of_mul_le_mul_left _ hu
    linarith only [hd.2.2.1,mul_le_mul_of_nonneg_left hd.2.1 hb.le,
      mul_nonneg (Small.alpha_le h.1.1 j).1 (sq_nonneg b)]
  have heh : G.excess j (b/4) ≤ 0.033 * b * H G j b := by
    have ht : b/4 ∈ Ioc (0:ℝ) b := ⟨by positivity,by linarith⟩
    have hl := (ha G (self_low h hm hb) j hj (b/4) ht).2.2.2
    apply le_of_mul_le_mul_left _ hu
    linarith only [hl,mul_le_mul_of_nonneg_left (gap_at h.1 hc hn hj ht.1).1 hk.le,
      mul_le_mul_of_nonneg_left hd.1 hb.le,mul_nonneg (Small.alpha_le h.1.1 j).1 (sq_nonneg b)]
  obtain ⟨i,hi,hij,y,hy,hy',hr'⟩ := middle_rival h.1 hb hh hel heh
  refine ⟨i,hi,y,hy,hy',?_⟩
  unfold weight
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Small.alpha_le h.1.1 i).1
  rcases hi with rfl | ⟨k,hk,rfl⟩
  · norm_num [fraction]
  · have hne : j ≠ k+1 := by rcases hij with rfl|hne <;> omega
    have hl := cdf_ratio (b:=b) (y:=y) h.2.2.2.2.1 hk hne (hy.2.trans (by linarith))
    change H G j y * _ ≤ H G j b * _ at hl
    simp only [fraction]
    apply le_of_mul_le_mul_left _ hh
    linarith only [hl,mul_le_mul_of_nonneg_right hr'
      (show 0 ≤ (G.law k).real (Iic b) from measureReal_nonneg)]


theorem conflict (hu : Universal) (h : G.CompactGame) (hc : G.calibrated)
    (hm : Small.Means G) (hd : Spare G) (hpos : 0 < c) (hn : NoFloor G)
    (hb : b ∈ Ioc 0 c) (ha : Accurate G b)
    (hj : j ∈ G.indices) (hs : supports (G.marks j) b) : False := by
  obtain ⟨i,hi,y,hy,hy',hw⟩ := rival_exists h hc hm hpos hn hb.1 ha hj hs
  have hx : y ∈ Ioc 0 b :=
    ⟨(by linarith only [hy.1,hb.1]),by linarith only [hy.2,hb.1]⟩
  have hk := mul_pos hpos (h.1.2.1.trans_le (Small.J_le h.1))
  have hp := mul_pos (mul_pos hk hb.1) (hn b hb.1)
  have he := comparison hu h hc hm hd hb ha hj
  have hf := comparison hu h hc hm hd hb ha hi
  have h0 := mul_le_mul_of_nonneg_right
    (weight_bounds h hc hm hb.1 ha hj ⟨hb.1,le_rfl⟩ hs).1 hb.1.le
  have h1 := mul_le_mul_of_nonneg_left (mean_deficit h.1 hy.2 hb.1) hk.le
  have h2 := mul_le_mul_of_nonneg_right
    (weight_bounds h hc hm hb.1 ha hi hx hy').1 hb.1.le
  have h3 := mul_le_mul_of_nonneg_right hw (sq_nonneg b)
  have h4 := mul_le_mul_of_nonneg_right hy.1
    (mul_nonneg (show 0 ≤ weight G i y from
      mul_nonneg (Small.alpha_le h.1.1 _).1 (frac_nonneg _ _ _)) hb.1.le)
  -- A single offer of size b requires the conditional mean to be near b.
  have hm' : 0.9998*(c*G.K₀*b*p G b) ≤ c*G.K₀*m G b := by linarith only [he,h0,hp]
  -- A rival in the middle interval forces a definite deficit in that mean.
  linarith only [hm',hf,h1,h2,h3,h4,hp]

end Sharp.PS.Floor
