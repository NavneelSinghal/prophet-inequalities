module

public import ProphetSecretary.Proofs.Games.CompactTail
public import ProphetSecretary.Proofs.Games.CompactData
import ProphetSecretary.Proofs.Games.CountLimit

/-! Constructing the limiting game from the tails of the individual
labels and the residual intensity. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Compact
open Game

variable {Γ : ℕ → Game} {N : Option ℕ} {J : ℝ} {g : ℝ → ℕ → ℝ} {r : ℝ → ℝ}

private theorem count_of_sum {G : Game} {x : ℝ} (hx : 0 < x)
    (ho : ∀ i ∈ G.active, Offer (G.law i)) (ht : G.ν (Ioi x) < ⊤)
    (hs : Summable (tail G x)) :
    G.intensity (Ioi x) < ⊤ ∧ G.count x = G.ν.real (Ioi x) + ∑' i, tail G x i := by
  have hn (i : ℕ) : 0 ≤ tail G x i := by unfold tail; split; exact measureReal_nonneg; exact le_rfl
  have he : G.intensity (Ioi x) = G.ν (Ioi x) + ENNReal.ofReal (∑' i, tail G x i) := by
    rw [intensity,add_apply,Measure.sum_apply _ measurableSet_Ioi,ENNReal.ofReal_tsum_of_nonneg hn hs]
    congr 1
    apply tsum_congr
    intro i
    by_cases hi : i ∈ G.active
    · have := (ho i hi).1
      rw [ite_eq_left hi,Measure.restrict_apply measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi hx.le),tail,ite_eq_left hi,ofReal_measureReal]
    · simp [tail,hi]
  rw [count,measureReal_def,he,ENNReal.toReal_add ht.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (tsum_nonneg hn)]
  exact ⟨ENNReal.add_lt_top.mpr ⟨ht,ENNReal.ofReal_lt_top⟩,rfl⟩

private theorem zero_stream {ν : Law} {B : ℝ} (h : ∀ᵐ x ∂ν, x ∈ Ioc 0 B)
    (hz : ∀ x > 0, ν (Ioi x) = 0) : ν = 0 := by
  have ht : ∀ᵐ x ∂ν, ∀ n : ℕ, x ∉ Ioi (1/((n:ℝ)+1)) :=
    ae_all_iff.mpr fun n => measure_eq_zero_iff_ae_notMem.mp (hz _ (by positivity))
  apply Measure.measure_univ_eq_zero.mp
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h,ht] with x hx hx' _
  obtain ⟨n,hn⟩ := (Cut.cutoff_tendsto.eventually_lt_const hx.1).exists
  exact hx' n hn

private theorem make_active (h : Rows Γ N) (k : ℕ) (hk : N = some k) :
    (⋃ n, (Γ n).active).Finite ∧ (⋃ n, (Γ n).active).ncard ≤ k := by
  have hl : (⋃ n, (Γ n).active) ⊆ Iio k := iUnion_subset (h.size k hk)
  have he : Iio k = (Finset.range k : Set ℕ) := by ext; simp
  exact ⟨(finite_Iio k).subset hl,by simpa only [he,ncard_coe_finset,Finset.card_range] using ncard_le_ncard hl (finite_Iio k)⟩

private theorem row_tail {G : Game} {B x : ℝ} (h : G.bounded B) (i : ℕ) :
    tail G x i ∈ Icc (0:ℝ) 1 ∧ (B ≤ x → tail G x i = 0) := by
  by_cases hi : i ∈ G.active
  · have := (h.2.2.1 i hi).1.1
    rw [tail,ite_eq_left hi]
    refine ⟨⟨measureReal_nonneg,by simp⟩,fun hx => ?_⟩
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
    exact measure_eq_zero_iff_ae_notMem.mpr
      ((h.2.2.1 i hi).2.mono fun _ hy => (hy.trans hx).not_gt)
  · simp [tail,hi]

/-- The right limits determine the positive tails of the laws. They
agree with the original pointwise limits at almost every threshold. -/
theorem make (h : Rows Γ N) (hj : Tendsto (fun n => (Γ n).J) atTop (𝓝 J))
    (hl : ∀ x > 0, ∀ i, Tendsto (fun n => tail (Γ n) x i) atTop (𝓝 (g x i)))
    (ht : ∀ x > 0, Tendsto (fun n => (Γ n).count x) atTop (𝓝 (r x + ∑' i, g x i)))
    (hs : ∀ x > 0, Summable (g x)) (ha : AntitoneOn r (Ioi 0))
    (hr : ∀ x > 0, 0 ≤ r x) (hz : ∀ k, N = some k → ∀ x > 0, r x = 0)
    (hc : 0 < c) : ∃ F, Limit Γ N F := by
  obtain ⟨v,hv,hb⟩ := h.bound
  have hJ : 0 ≤ J := ge_of_tendsto hj (.of_forall fun n => (h.regular n).1.2.1)
  have hprice : J ∈ Icc (1-c) c :=
    ⟨le_of_tendsto_of_tendsto (hv.const_sub 1) hj (.of_forall fun n => (hb n).2.2.1),
      le_of_tendsto_of_tendsto hj hv (.of_forall fun n => (hb n).2.2.2)⟩
  have hg (i : ℕ) : AntitoneOn (fun x => g x i) (Ioi 0) := by
    intro x hx y hy hxy
    refine le_of_tendsto_of_tendsto (hl y hy i) (hl x hx i) (.of_forall fun n => ?_)
    by_cases hi : i ∈ (Γ n).active
    · have := ((h.regular n).1.2.2.1 i hi).1.1
      simp only [tail,hi,ite_true]
      exact measureReal_mono (Ioi_subset_Ioi hxy)
    · simp [tail,hi]
  have hg0 (i : ℕ) (x : ℝ) (hx : 0 < x) : 0 ≤ g x i :=
    ge_of_tendsto (hl x hx i) (.of_forall fun n => (row_tail (hb n).1 i).1.1)
  have hg1 (i : ℕ) (x : ℝ) (hx : 0 < x) : g x i ≤ 1 :=
    le_of_tendsto (hl x hx i) (.of_forall fun n => (row_tail (hb n).1 i).1.2)
  have hgB (i : ℕ) (x : ℝ) (hx : c < x) : g x i = 0 := by
    apply tendsto_nhds_unique (hl x (hc.trans hx) i)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hv.eventually_lt_const hx] with n hn
    exact ((row_tail (hb n).1 i).2 hn.le).symm
  have hrB (x : ℝ) (hx : c < x) : r x = 0 := by
    have hh := ht x (hc.trans hx)
    simp only [funext (fun i => hgB i x hx),tsum_zero,add_zero] at hh
    apply tendsto_nhds_unique hh
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hv.eventually_lt_const hx] with n hn
    exact (CountLimit.count_zero (hb n).1 hn.le).symm
  choose μ ho hu hμ using fun i => label_law hc (hg i) (hg0 i) (hgB i) (hg1 i)
  obtain ⟨ν,hν,hν'⟩ := stream_law hc ha hr hrB
  let F : Game := ⟨⋃ n, (Γ n).active,μ,ν,J,0⟩
  have htail (x : ℝ) (hx : 0 < x) (i : ℕ) :
      tail F x i = rightTail (fun y => g y i) x := by
    unfold tail
    split
    · exact hμ i x hx
    · rename_i hi
      have hzero : g x i = 0 := by
        apply tendsto_nhds_unique (hl x hx i)
        refine tendsto_const_nhds.congr' (.of_forall fun n => ?_)
        exact (ite_eq_right (show i ∉ (Γ n).active from fun he => hi (mem_iUnion.mpr ⟨n,he⟩))).symm
      exact le_antisymm (tail_nonneg (hg i) (hg0 i) hx) ((tail_le (hg i) hx).trans_eq hzero)
  have hle (x : ℝ) (hx : 0 < x) (i : ℕ) : tail F x i ≤ g x i :=
    (htail x hx i).trans_le (tail_le (hg i) hx)
  have hsum (x : ℝ) (hx : 0 < x) : Summable (tail F x) :=
    Summable.of_nonneg_of_le (fun i => (htail x hx i).symm ▸ tail_nonneg (hg i) (hg0 i) hx)
      (hle x hx) (hs x hx)
  have hcount (x : ℝ) (hx : 0 < x) :=
    count_of_sum (G := F) hx (fun i _ => ho i) (hν' x hx).1 (hsum x hx)
  have hν0 : ν {0} = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (hν.mono fun _ hx => hx.1.ne')
  have hbound : F.bounded c :=
    ⟨hc.le,hJ,fun i _ => ⟨ho i,hu i⟩,hν.mono fun _ hx => Ioc_subset_Icc_self hx,
      hν0.trans_lt ENNReal.zero_lt_top,fun x hx => (hcount x hx).1⟩
  refine ⟨F,h,⟨⟨c,hbound⟩,rfl,hν0⟩,hprice,hbound,?_,?_,rfl,hj,?_⟩
  · obtain ⟨K,δ,hK,hδ,hlog⟩ := h.counts.2
    refine ⟨K,δ,hK,hδ,fun x hx => le_trans ?_ (hlog x hx)⟩
    apply Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (show 0 ≤ F.count x from measureReal_nonneg))
    rw [(ht x hx.1).limsup_eq,(hcount x hx.1).2]
    exact add_le_add le_rfl (add_le_add ((hν' x hx.1).2.trans_le (tail_le ha hx.1))
      ((hsum x hx.1).tsum_le_tsum (hle x hx.1) (hs x hx.1)))
  · intro k hk
    obtain ⟨hfin,hsize⟩ := make_active h k hk
    refine ⟨hfin,hsize,zero_stream hν ?_⟩
    intro x hx
    apply (measureReal_eq_zero_iff (hν' x hx).1.ne).mp
    exact le_antisymm ((hν' x hx).2.trans_le ((tail_le ha hx).trans_eq (hz k hk x hx)))
      measureReal_nonneg
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,tail_ae ha hr,
      ae_all_iff.mpr (fun i => tail_ae (hg i) (hg0 i))] with x hx hx' hxi
    have he : tail F x = g x := funext fun i => (htail x hx i).trans (hxi i)
    rw [(hcount x hx).2,he,show F.ν.real (Ioi x) = r x from (hν' x hx).2.trans hx']
    exact ⟨ht x hx,hl x hx⟩

end Sharp.PS.Compact
