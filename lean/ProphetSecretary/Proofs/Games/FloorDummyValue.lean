module

public import ProphetSecretary.Proofs.Games.CalLabelLaw
public import ProphetSecretary.Proofs.Games.NextStep

/-! A label paying zero can be simulated using the policy's random seed
as its uniform clock. The optimal threshold rule never takes that label. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Floor.Dummy
open Game

variable {G : Game} {i : ℕ} {B : ℝ}

theorem sample_eq (hz : G.law i = Measure.dirac 0) :
    (G.without (i+1)).sample = G.sample := by
  unfold sample
  congr 2
  funext k
  by_cases hk : k = i
  · subst k; simp [without,hz]
  · simp [without,hk]

private theorem simulate_map (h : G.bounded B) (hz : G.law i = Measure.dirac 0) :
    MeasurePreserving (fun z : ℝ × Sample => refresh i (z.1,0) z.2)
      (uniform.prod (G.without (i+1)).sample) G.sample := by
  have := sample_prob h
  have hm : MeasurePreserving (fun t => (t,(0:ℝ))) uniform (G.clocks i) := by
    refine ⟨measurable_prodMk_right,?_⟩
    simp [clocks,hz,Measure.prod_dirac]
  rw [sample_eq hz]
  exact (refresh_map h i).comp (hm.prod (MeasurePreserving.id G.sample))

private def simulate (G : Game) (i : ℕ) : Policy :=
  fun u E e => G.optimal 0 (if u < e.1 then insert (u,i+1,0) E else E) e

private theorem omit_events (G : Game) (i : ℕ) (w : Sample) :
    {e ∈ G.events w | i+1 = 0 ∨ source e ≠ i+1} = (G.without (i+1)).events w := by
  ext e
  constructor
  · rintro ⟨⟨k,hk,rfl⟩|⟨p,hp,rfl⟩,hne⟩
    · exact .inl ⟨k,⟨hk,hne.resolve_left (Nat.succ_ne_zero _)⟩,rfl⟩
    · exact .inr ⟨p,hp,rfl⟩
  · rintro (⟨k,⟨hk,hne⟩,rfl⟩|⟨p,hp,rfl⟩)
    · exact ⟨.inl ⟨k,hk,rfl⟩,.inr hne⟩
    · exact ⟨.inr ⟨p,hp,rfl⟩,.inr (Nat.succ_ne_zero _).symm⟩

private theorem simulate_eq (h : G.bounded B) (hb : G.bonus = 0) (hi : i ∈ G.active)
    (z : ℝ × Sample) :
    (G.without (i+1)).candidates (simulate G i) z =
      G.candidates G.optimal (0,refresh i (z.1,0) z.2) := by
  let d : Event := (z.1,i+1,0)
  let E := (G.without (i+1)).events z.2
  have he : G.events (refresh i (z.1,0) z.2) = insert d E := by
    rw [Cal.Label.fresh_events hi,omit_events]
  have hh (e : Event) : {b ∈ insert d E | b.1 < e.1} =
      if z.1 < e.1 then insert d {b ∈ E | b.1 < e.1} else {b ∈ E | b.1 < e.1} := by
    ext b
    by_cases hbd : b = d
    · subst b
      split <;> simp_all only [mem_ofPred_eq,mem_insert_iff,d,true_or,true_and,and_false]
    · split <;> simp [hbd]
  change eligible (simulate G i) z.1 E = eligible G.optimal 0 _
  rw [he]
  ext e
  simp only [eligible,mem_ofPred_eq,simulate,hh]
  constructor
  · exact fun h => ⟨.inr h.1,h.2⟩
  · rintro ⟨rfl|hem,hp⟩
    · exfalso
      exact (mul_nonneg (show 0 ≤ remaining d from le_max_left _ _) h.2.1).trans
        (wait_le_price h hb _ d) |>.not_gt hp
    · exact ⟨hem,hp⟩

theorem V_eq (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (hz : G.law i = Measure.dirac 0) :
    G.V = (G.without (i+1)).V := by
  by_cases hi : i ∈ G.active
  · have := sample_prob h
    have mp := simulate_map h hz
    have hl := Cut.legal_opt h hb hJ
    have hl' : (G.without (i+1)).Legal (simulate G i) := by
      refine legal_of_decisions ?_ ?_
      · intro e he
        simp_rw [simulate_eq h hb hi]
        exact measurable_candidates_comp hl (measurable_const.prodMk mp.measurable)
          (he.comp measurable_snd)
      · obtain ⟨u,hu⟩ := (Measure.ae_ae_of_ae_prod hl.2.2).exists
        simp_rw [simulate_eq h hb hi]
        exact mp.quasiMeasurePreserving.ae hu
    refine le_antisymm ?_ (V_active_mono (S := (G.without (i+1)).active) h (fun _ hx => hx.1))
    refine le_trans (le_of_eq ?_) (value_le_V (bounded_without h _) hl')
    rw [← Next.optimal h hb hJ]
    have hm : Measurable (fun w => G.score (G.picked w)) :=
      G.measurable_score.comp (hl.1.comp (measurable_const.prodMk measurable_id))
    change (∫ z, G.score (G.picked z.2) ∂uniform.prod G.sample) = _
    rw [integral_pull measurePreserving_snd hm,← integral_pull mp hm]
    apply integral_congr_ae
    filter_upwards with z
    exact congrArg (fun E => G.score (first E)) (simulate_eq h hb hi z).symm
  · have he : (G.without (i+1)) = G := by
      have ha : {k ∈ G.active | k+1 ≠ i+1} = G.active := by
        ext k
        exact ⟨fun h => h.1,fun hk => ⟨hk,fun hh => hi (Nat.succ.inj hh ▸ hk)⟩⟩
      simp only [without,ha]
    rw [he]

private theorem prices (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (hz : G.law i = Measure.dirac 0) (w : Sample) (e : Event) (ht : e.1 < 1) :
    G.price {b ∈ {b ∈ G.events w | i+1 = 0 ∨ source b ≠ i+1} | b.1 < e.1} e =
    G.price {b ∈ {b ∈ G.events w | 0 = 0 ∨ source b ≠ 0} | b.1 < e.1} e := by
  have hr : remaining e ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_max_of_lt_right (lt_min zero_lt_one (sub_pos.mpr ht)),
      max_le zero_le_one (min_le_left _ _)⟩
  have hv (S : Set ℕ) : G.v S (remaining e) = ((G.subset S (remaining e)).without (i+1)).V :=
    V_eq (bounded_subset h S (Ioc_subset_Icc_self hr)) hb (mul_pos hr.1 hJ) hz
  rw [withheld_price,withheld_price,hv,hv]
  congr 1
  simp only [without,Game.subset]
  congr 1
  ext k
  by_cases hk : k = i <;> simp [hk]

theorem alpha (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (hi : i ∈ G.active) (hz : G.law i = Measure.dirac 0) :
    G.α (i+1) = G.α 0 := by
  have hm : ∀ᵐ w ∂G.sample, (w.1 i).2 = 0 := by
    apply (mark_marginal h i hi).quasiMeasurePreserving.ae (p := fun x => x = 0)
    simp [hz]
  unfold α prob
  apply measureReal_congr
  filter_upwards [hm] with w hw

  constructor
  · rintro hh e ⟨⟨he,_⟩,hp⟩
    by_contra! hlt
    have hn : source e ≠ i+1 := by
      intro hj
      have ha : amount e = 0 := by rw [Cal.Label.label_eq he hj]; exact hw
      have hx := (mul_nonneg (show 0 ≤ remaining e from le_max_left _ _) h.2.1).trans_lt
        ((wait_le_price h hb _ _).trans_lt hp)
      exact hx.ne ha.symm
    exact hlt.not_ge (hh e ⟨⟨he,.inr hn⟩,(prices h hb hJ hz w e hlt).trans_lt hp⟩)
  · rintro hh e ⟨⟨he,_⟩,hp⟩
    by_contra! hlt
    exact hlt.not_ge (hh e ⟨⟨he,.inl rfl⟩,(prices h hb hJ hz w e hlt).symm.trans_lt hp⟩)

end Sharp.PS.Floor.Dummy
