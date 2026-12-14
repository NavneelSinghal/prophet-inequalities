module

public import ProphetSecretary.Proofs.Games.ClipPayStep

/-! The auxiliary game with independent uniform arrival times.
Condition on the sorted times and apply the finite prefix bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal Sharp.Cloud

namespace Sharp.PS.Clip
open Sharp.PS.Finite Sharp.PS.Clocks

variable {G : Game} {r : Policy} {B : ℝ} {n : ℕ} {X : Family n}

def reached (G : Game) (r : Policy) (i : ℕ) (z : ℝ × Sample) : ℝ :=
  ind ((z.2.1 i).1 ≤ elapsed (G.play r z))

theorem measurable_reached (hr : G.Legal r) (i : ℕ) : Measurable (reached G r i) :=
  Measurable.ite (measurableSet_le ((measurable_pi_apply i).comp measurable_snd.fst).fst
    (measurable_const.min hr.1.fst)) measurable_const measurable_const

theorem integrable_reached (h : G.bounded B) (hr : G.Legal r) (i : ℕ) :
    Integrable (reached G r i) (uniform.prod G.sample) := by
  have := Game.sample_prob h
  refine Integrable.of_bound (measurable_reached hr i).aestronglyMeasurable 1 ?_
  filter_upwards with z
  unfold reached ind
  split <;> simp

theorem integrable_amount (h : G.bounded B) (hr : G.Legal r) :
    Integrable (fun z => amount (G.play r z)) (uniform.prod G.sample) := by
  have := Game.sample_prob h
  refine Integrable.of_bound hr.1.snd.snd.aestronglyMeasurable B ?_
  have ha : ∀ᵐ ω ∂G.sample, ∀ e ∈ G.events ω, 0 ≤ amount e :=
    Game.amounts_ae h (p := fun x => 0 ≤ x) le_rfl (fun i hi => (h.2.2.1 i hi).1.2.1)
      (h.2.2.2.1.mono fun _ hx => hx.1)
  have he := (measurePreserving_snd (μ := uniform) (ν := G.sample)).quasiMeasurePreserving
  filter_upwards [he.ae ha, he.ae (Game.amounts_bounded h)] with z hl hu
  rcases G.play_mem_or_expiry r z with hp | hp
  · rw [Real.norm_eq_abs,abs_of_nonneg (hl _ hp)]
    exact hu _ hp
  · simpa [hp,amount,expiry] using h.1

def pay (X : Family n) (r : Policy) (z : ℝ × Sample) :=
  amount ((clipped X).play r z) + ∑ i, payment X i * reached (clipped X) r i.val z

theorem measurable_pay (hr : (clipped X).Legal r) : Measurable (pay X r) :=
  hr.1.snd.snd.add (Finset.measurable_fun_sum _ fun _ _ =>
    measurable_const.mul (measurable_reached hr _))

theorem integrable_pay (hX : ∀ i, Offer (X i)) (hr : (clipped X).Legal r) :
    Integrable (pay X r) (uniform.prod (clipped X).sample) :=
  (integrable_amount (bounded hX) hr).add (integrable_finsetSum _ fun i _ =>
    (integrable_reached (bounded hX) hr i.val).const_mul (payment X i))

def encodedPay (X : Family n) (r : Policy) (t : Fin n → ℝ) (z : Draw n) :=
  pay X r (z.2,encode Fin.valEmbedding t z.1)

private theorem encode_val (t x : Fin n → ℝ) (i : Fin n) :
    (encode Fin.valEmbedding t x).1 i.val = (t i,x i) :=
  encode_at Fin.valEmbedding t x i

/-- The payoff depends only on the active clocks, the clipped marks and the seed. -/
theorem integral_pay (hX : ∀ i, Offer (X i)) (hr : (clipped X).Legal r) :
    (∫ z, pay X r z ∂uniform.prod (clipped X).sample) =
      (∫ t, ∫ z, encodedPay X r t z ∂draws (offers X) ∂clocks n) ∧
    Integrable (fun t => ∫ z, encodedPay X r t z ∂draws (offers X)) (clocks n) := by
  have := Game.sample_prob (bounded hX)
  have := prob_draws (offer hX)
  have : ∀ i, IsProbabilityMeasure (offers X i) := fun i => (offer hX i).1
  have : IsProbabilityMeasure (clocks n) := by unfold clocks; infer_instance
  let f := fun z : (Fin n → ℝ) × Draw n => encodedPay X r z.1 z.2
  have hf : Measurable f := (measurable_pay hr).comp
    (measurable_snd.snd.prodMk ((measurable_encode Fin.valEmbedding).comp
      (measurable_fst.prodMk measurable_snd.fst)))
  let p := fun z : Sample × ℝ =>
    (times (n := n) Fin.valEmbedding z.1, marks (n := n) Fin.valEmbedding z.1,z.2)
  have mp : MeasurePreserving p ((clipped X).sample.prod uniform)
      ((clocks n).prod (draws (offers X))) :=
    (measurePreserving_prodAssoc (clocks n) (Measure.pi (offers X)) uniform).comp
      ((projection (bounded hX) (realizes X) (offer hX)).prod (MeasurePreserving.id uniform))
  have he : f ∘ p =ᵐ[(clipped X).sample.prod uniform]
      (fun z : Sample × ℝ => pay X r z.swap) := by
    filter_upwards [(measurePreserving_fst (ν := uniform)).quasiMeasurePreserving.ae
      (empty_stream (bounded hX) (realizes X).stream)] with z hz
    change pay X r (z.2, encode Fin.valEmbedding (times Fin.valEmbedding z.1)
      (marks Fin.valEmbedding z.1)) = pay X r (z.2,z.1)
    simp only [pay,reached,Game.play,encode_events (realizes X),events_eq (realizes X) z.1 hz,
      encode_val,times,Fin.valEmbedding_apply]
  have hi := (mp.integrable_comp hf.aestronglyMeasurable).mp
    ((integrable_pay hX hr).swap.congr he.symm)
  refine ⟨?_,hi.integral_prod_left⟩
  rw [← integral_prod_swap,← integral_congr_ae he]
  change (∫ z, f (p z) ∂(clipped X).sample.prod uniform) = _
  rw [← integral_map mp.measurable.aemeasurable (mp.map_eq.symm ▸ hf.aestronglyMeasurable),
    mp.map_eq,integral_prod f hi]

/-- For distinct clocks the first eligible offer occurs no later than
any particular eligible offer. -/
private theorem elapsed_le {a : Fin n ↪ ℕ} {t x : Fin n → ℝ} (ht : StrictMono t)
    {σ : Order n} {u : ℝ} {e : Event}
    (he : e ∈ eligible r u (points a (assign t σ) x)) :
    elapsed (first (eligible r u (points a (assign t σ) x))) ≤ e.1 := by
  let A := eligible r u (points a (assign t σ) x)
  have hA : A ⊆ range (offerAt a t x σ) := by
    rw [← points_eq]
    exact fun _ h => h.1
  obtain ⟨b,hb,hmin⟩ := exists_min_image A Prod.fst ((finite_range _).subset hA) ⟨e,he⟩
  have hf : firstIn A b := ⟨hb,hmin⟩
  have hu : ∃! c, firstIn A c := by
    refine ⟨b,hf,fun c hc => ?_⟩
    obtain ⟨i,rfl⟩ := hA hb
    obtain ⟨j,rfl⟩ := hA hc.1
    have hij : i = j := ht.injective (le_antisymm (hf.2 _ hc.1) (hc.2 _ hb))
    rw [hij]
  change elapsed (first A) ≤ e.1
  rw [first,dite_eq_left hu,hu.unique hu.exists.choose_spec hf]
  exact (min_le_right _ _).trans (hf.2 e he)

theorem encoded_bound (hX : ∀ i, Offer (X i)) (hr : (clipped X).Legal r)
    {t : Fin n → ℝ} (ht : StrictMono t) :
    (∑ σ : Order n, ∫ z, encodedPay X r (assign t σ) z ∂draws (offers X)) ≤
      (Fintype.card (Order n) : ℝ) * secretary X := by
  have := prob_draws (offer hX)
  let r' := prefixRule hr Fin.valEmbedding t
  have hc : corresponds Fin.valEmbedding r t r' := prefix_take_iff (realizes X) hr ht
  let obs := fun (σ : Order n) (z : Draw n) => (z.2,encode Fin.valEmbedding (assign t σ) z.1)
  have he (σ) (z) : amount ((clipped X).play r (obs σ z)) = reward r' σ z.1 z.2 := by
    unfold Game.play obs
    rw [encode_events (realizes X)]
    exact (reward_eq ht σ z.1 z.2 r' (fun i => hc σ i z.1 z.2)).symm
  refine prefix_bound hX r' (fun σ => encodedPay X r (assign t σ)) ?_ ?_
  · intro σ
    have ha : Integrable (fun z => amount ((clipped X).play r (obs σ z))) (draws (offers X)) := by
      have hi := potential_int (offers X) r' σ (offer hX) n le_rfl
      exact hi.congr (.of_forall fun z => (potential_end ..).trans (he σ z).symm)
    have hm : Measurable (obs σ) := measurable_snd.prodMk
      ((measurable_encode Fin.valEmbedding).comp
        ((measurable_const (a := assign t σ)).prodMk measurable_fst))
    have hj (i : Fin n) : Integrable (fun z => reached (clipped X) r i.val (obs σ z))
        (draws (offers X)) := by
      refine Integrable.of_bound ((measurable_reached hr i.val).comp hm).aestronglyMeasurable 1 ?_
      filter_upwards with z
      unfold reached ind
      split <;> simp
    exact ha.add (integrable_finsetSum _ fun i _ => (hj i).const_mul (payment X i))
  · intro σ z
    let p := fun i : Fin n => ((obs σ z).2.1 i.val).1 ≤ elapsed ((clipped X).play r (obs σ z))
    change amount ((clipped X).play r (obs σ z)) + (∑ i, payment X i * ind (p i)) ≤ _
    rw [he]
    apply reward_bound
    intro i hi j hj hj'
    have hle := elapsed_le ht ((hc σ j z.1 z.2).mp hj')
    unfold p obs Game.play at hi
    rw [encode_events (realizes X),encode_val] at hi
    have hji : t i ≤ t j := by simpa [assign,offerAt] using hi.trans hle
    exact (ht (show j < i from hj)).not_ge hji

theorem pay_bound {n : ℕ} {X : Family n} (hX : ∀ i, Offer (X i))
    {r : Policy} (hr : (clipped X).Legal r) :
    let G := clipped X
    (∫ z, amount (G.play r z) ∂uniform.prod G.sample) +
      (∑ i : Fin n, payment X i * ∫ z, reached G r i.val z ∂uniform.prod G.sample) ≤
      secretary X := by
  have : IsProbabilityMeasure (clocks n) := by unfold clocks; infer_instance
  have hp := integral_pay hX hr
  let f := fun t => ∫ z, encodedPay X r t z ∂draws (offers X)
  let F := fun t => ∑ σ : Order n, f (assign (t ∘ Tuple.sort t) σ)
  have hi : Integrable F (clocks n) := by
    unfold F
    simp_rw [← sum_sorted]
    exact integrable_finsetSum _ (fun σ _ => (assign_preserves σ).integrable_comp_of_integrable hp.2)
  suffices (∫ z, pay X r z ∂uniform.prod (clipped X).sample) ≤ secretary X by
    have hj (i : Fin n) : Integrable (fun z => payment X i * reached (clipped X) r i.val z)
        (uniform.prod (clipped X).sample) :=
      (integrable_reached (bounded hX) hr i.val).const_mul _
    unfold pay at this
    rw [integral_add (integrable_amount (bounded hX) hr)
      (integrable_finsetSum _ (fun i _ => hj i)),integral_finsetSum _ (fun i _ => hj i)] at this
    simp_rw [integral_const_mul] at this
    exact this
  have hcard : 0 < (Fintype.card (Order n) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hcard).mp
  rw [hp.1, integral_sorted f hp.2]
  let K := (Fintype.card (Order n) : ℝ) * secretary X
  have hK : (∫ _t, K ∂clocks n) = K := by simp
  refine le_trans (integral_mono_ae hi (integrable_const K) ?_) hK.le
  filter_upwards [distinct n] with t ht
  exact encoded_bound hX hr ((Tuple.monotone_sort t).strictMono_of_injective
    (ht.comp (Tuple.sort t).injective))

end Sharp.PS.Clip
