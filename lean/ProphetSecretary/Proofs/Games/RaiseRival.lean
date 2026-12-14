module

public import ProphetSecretary.Proofs.Games.RaiseData
public import ProphetSecretary.Proofs.Games.FirstReachLaw
public import ProphetSecretary.Proofs.Games.SlotsMaximum

/-! The rival maximum after removing all offers strictly below the cutoff.
The no-tie assumption is needed only for the distribution of the maximum. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Raise
open Game
variable {G : Game} {i : ℕ} {B x y : ℝ}

private def avoid (G : Game) (i : ℕ) (D : Set ℝ) : ℝ≥0∞ :=
  (∏' k : ℕ, if k ∈ G.active ∧ k ≠ i then G.law k Dᶜ else 1) *
    ENNReal.ofReal (exp (-G.ν.real D))

private theorem avoid_anti (h : G.bounded B) [IsFiniteMeasure G.ν] (i : ℕ) :
    Antitone (avoid G i) := by
  intro A D hs
  have hp (A : Set ℝ) (k : ℕ) : (if k ∈ G.active ∧ k ≠ i then G.law k Aᶜ else 1) ≤ 1 := by
    split
    next hk =>
      have := (h.2.2.1 k hk.1).1.1
      exact prob_le_one
    exact le_rfl
  unfold avoid
  refine mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (neg_le_neg (measureReal_mono hs))))
  refine le_of_tendsto_of_tendsto' (ENNReal.multipliable_of_le_one (hp D)).hasProd
    (ENNReal.multipliable_of_le_one (hp A)).hasProd ?_
  intro s
  apply Finset.prod_le_prod
  intro k _
  split
  · exact measure_mono (compl_subset_compl.mpr hs)
  exact le_rfl

private theorem rival_cdf (h : G.bounded B) [IsFiniteMeasure G.ν] (i : ℕ) (hx : 0 ≤ x) :
    G.sample {w | G.rivals (i+1) w ≤ x} = avoid G i (Ioi x) := by
  let F := G.without (i+1)
  have he : F.sample.map F.M = G.sample.map (G.rivals (i+1)) := by
    let S := F.active
    have mp : MeasurePreserving (Pending.project S) G.sample F.sample :=
      Pending.project_map h (fun _ hi => hi.1)
    rw [← mp.map_eq,Measure.map_map F.measurable_M mp.measurable]
    congr 1
    funext w
    rw [Function.comp_apply,Prophet.rivals_eq]
    have hev : F.events (Pending.project S w) = F.events w := by
      unfold events
      have hl : (fun i => (((Pending.project S w).1 i).1,i+1,((Pending.project S w).1 i).2)) '' S =
          (fun i => ((w.1 i).1,i+1,(w.1 i).2)) '' S :=
        image_congr fun i hi => by simp [Pending.project,Pending.mark,hi]
      rw [hl]
      rfl
    exact congrArg maximum hev
  have hm : Measurable (G.rivals (i+1)) := by
    rw [funext (Prophet.rivals_eq G i)]
    exact F.measurable_M
  change G.sample (G.rivals (i+1) ⁻¹' Iic x) = _
  rw [← Measure.map_apply hm measurableSet_Iic,← he,Slots.maximum_Iic
    (G := F) (bounded_without h (i+1)) hx,avoid,compl_Ioi]
  have hs : Slots.streamCDF F.ν x = ENNReal.ofReal (exp (-G.ν.real (Ioi x))) :=
    (Slots.band_hasProd G.ν hx).tprod_eq.trans (Slots.maxLaw_Iic G.ν hx)
  rw [hs]
  congr 1
  apply tprod_congr
  intro k
  have ha : k ∈ F.active ↔ k ∈ G.active ∧ k ≠ i := by simp [F,without]
  by_cases hk : k ∈ G.active ∧ k ≠ i
  · have := (h.2.2.1 k hk.1).1.1
    simp [Slots.below,clocks,ha,hk,show F.law = G.law from rfl,Measure.prod_prod]
  simp [Slots.below,clocks,ha,hk]

private theorem avoid_old (h : Setup G i y) (ho : (old G i y).bounded G.V) (hx : 0 ≤ x) :
    (old G i y).sample {w | (old G i y).rivals (i+1) w ≤ x} =
      avoid G i (Ioi x ∩ Ici y) := by
  have : IsFiniteMeasure G.ν := ⟨(First.stream_pos h.unit).1⟩
  have : IsFiniteMeasure (old G i y).ν := inferInstanceAs (IsFiniteMeasure (G.ν.restrict (Ici y)))
  rw [rival_cdf ho i hx,avoid,avoid,show (old G i y).ν = G.ν.restrict (Ici y) from rfl,
    measureReal_restrict_apply measurableSet_Ioi]
  congr 1
  apply tprod_congr
  intro k
  have ha : (old G i y).active = G.active := rfl
  rw [ha]
  split
  next hk =>
    have := (h.bound.2.2.1 k hk.1).1.1
    have := (ho.2.2.1 k hk.1).1.1
    rw [prob_compl_eq_one_sub measurableSet_Ioi,
      prob_compl_eq_one_sub (measurableSet_Ioi.inter measurableSet_Ici)]
    simp [old,hk.2,erase,Measure.restrict_apply measurableSet_Ioi,
      Measure.dirac_apply' _ measurableSet_Ioi,indicator_of_notMem
        (show (0:ℝ) ∉ Ioi x from not_lt.mpr hx)]
  rfl

theorem old_rival (h : Setup G i y) (ho : (old G i y).bounded G.V) (hx : 0 ≤ x) :
    prob (old G i y).sample (fun w => (old G i y).rivals (i+1) w ≤ x) =
      prob G.sample (fun w => G.rivals (i+1) w ≤ max x y) := by
  have : IsFiniteMeasure G.ν := ⟨(First.stream_pos h.unit).1⟩
  have := sample_prob ho
  have hy := h.level.1
  rcases le_or_gt y x with hxy|hxy
  · rw [max_eq_left hxy,prob,prob,measureReal_def,measureReal_def,avoid_old h ho hx,
      inter_eq_left.mpr (show Ioi x ⊆ Ici y from fun _ hz => hxy.trans (le_of_lt hz)),
      rival_cdf h.bound i hx]
  rw [max_eq_right hxy.le]
  apply le_antisymm
  · unfold prob Measure.real
    refine ENNReal.toReal_mono (by have := sample_prob h.bound; exact measure_ne_top _ _) ?_
    rw [avoid_old h ho hx,rival_cdf h.bound i hy.le]
    exact avoid_anti h.bound i (fun _ hz => ⟨hxy.trans hz,le_of_lt hz⟩)
  rw [← h.eq]
  unfold Game.beat prob Measure.real
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [avoid_old h ho hx]
  obtain ⟨u,hu,hl,ht⟩ := exists_seq_strictMono_tendsto y
  let D (n : ℕ) := {w | G.rivals (i+1) w ≤ max 0 (u n)}
  have hm : Monotone D :=
    fun _ _ hab _ hw => le_trans hw (max_le_max le_rfl (hu.monotone hab))
  have he : {w | G.rivals (i+1) w < y} = ⋃ n, D n := by
    ext w
    rw [mem_iUnion]
    refine ⟨fun hw => ?_,fun ⟨n,hn⟩ => lt_of_le_of_lt hn (max_lt hy (hl n))⟩
    obtain ⟨n,hn⟩ := (ht.eventually_const_lt (show G.rivals (i+1) w < y from hw)).exists
    exact ⟨n,hn.le.trans (le_max_right _ _)⟩
  rw [he,hm.measure_iUnion]
  apply iSup_le
  intro n
  unfold D
  rw [rival_cdf h.bound i (le_max_left _ _)]
  exact avoid_anti h.bound i (fun _ hz => lt_of_lt_of_le (max_lt hy (hl n)) hz.2)

end Sharp.PS.Raise
