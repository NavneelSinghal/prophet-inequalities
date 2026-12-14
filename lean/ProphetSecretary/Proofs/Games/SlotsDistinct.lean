module

public import ProphetSecretary.Proofs.Games.Sample

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp.Game

variable {G : Game} {B : ℝ}

theorem pair_infinitePi {α : Type} [MeasurableSpace α] (μ : ℕ → Measure α)
    [∀ i, IsProbabilityMeasure (μ i)] {i j : ℕ} (h : i ≠ j) :
    MeasurePreserving (fun w => (w i,w j)) (Measure.infinitePi μ) ((μ i).prod (μ j)) := by
  have hm : Measurable (fun w : ℕ → α => (w i,w j)) := by fun_prop
  refine ⟨hm, Eq.symm (Measure.prod_eq ?_)⟩
  intro s t hs ht
  let T (k : ℕ) := if k = i then s else t
  have hT (k : ℕ) : MeasurableSet (T k) := by unfold T; split_ifs <;> assumption
  have he : (fun w : ℕ → α => (w i,w j)) ⁻¹' (s ×ˢ t) =
      (↑({i,j} : Finset ℕ) : Set ℕ).pi T := by
    ext w
    simp [T,h.symm]
  rw [Measure.map_apply hm (hs.prod ht), he,Measure.infinitePi_pi _ (fun k _ => hT k),
    Finset.prod_pair h]
  simp [T,h.symm]

theorem clock_fst (h : G.bounded B) (i : ℕ) :
    MeasurePreserving Prod.fst (G.clocks i) uniform := by
  unfold clocks
  split_ifs with hi
  · have := (h.2.2.1 i hi).1.1
    exact measurePreserving_fst
  · exact measurePreserving_fst

theorem batch_time (h : G.bounded B) (k j : ℕ) :
    MeasurePreserving (fun b : Batch => (b.2 j).1) (G.batches k) uniform := by
  have := band_finite h k
  let ρ := uniform.prod (normalize (G.ν.restrict (band k)))
  exact measurePreserving_fst.comp
    ((measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) j).comp measurePreserving_snd)

/-- Label times and all the stored times for each Poisson band are
pairwise independent uniforms, including unused positions. -/
theorem ticket_pair_time (h : G.bounded B) {i j : Ticket} (hij : i ≠ j) :
    MeasurePreserving (fun ω => ((readEvent ω i).1,(readEvent ω j).1)) G.sample
      (uniform.prod uniform) := by
  have := clocks_prob h
  have := batches_prob h
  have hl (a : ℕ) := (clock_fst h a).comp (measurePreserving_eval_infinitePi G.clocks a)
  have hs (k b : ℕ) := (batch_time h k b).comp (measurePreserving_eval_infinitePi G.batches k)
  rcases i with a|⟨k,a⟩ <;> rcases j with b|⟨l,b⟩
  · have hn : a ≠ b := fun he => hij (by rw [he])
    exact ((clock_fst h a).prod (clock_fst h b)).comp ((pair_infinitePi G.clocks hn).comp
      (measurePreserving_fst (ν:=Measure.infinitePi G.batches)))
  · exact (hl a).prod (hs l b)
  · have hswap : MeasurePreserving Prod.swap (uniform.prod uniform) (uniform.prod uniform) :=
      ⟨measurable_swap,Measure.prod_swap⟩
    exact hswap.comp ((hl b).prod (hs k a))
  · by_cases hk : k = l
    · subst l
      have hn : a ≠ b := fun he => hij (by rw [he])
      have := band_finite h k
      let ρ := uniform.prod (normalize (G.ν.restrict (band k)))
      have hp : MeasurePreserving Prod.fst ρ uniform := measurePreserving_fst
      exact (hp.prod hp).comp ((pair_infinitePi (fun _ : ℕ => ρ) hn).comp
        (measurePreserving_snd.comp (batch_marginal h k)))
    · exact ((batch_time h k a).prod (batch_time h l b)).comp
        ((pair_infinitePi G.batches hk).comp
          (measurePreserving_snd (μ:=Measure.infinitePi G.clocks)))

theorem ticket_times_distinct (h : G.bounded B) :
    ∀ᵐ ω ∂G.sample, Function.Injective (fun i => (readEvent ω i).1) := by
  have hne : ∀ᵐ p ∂uniform.prod uniform, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    filter_upwards with x
    change ∀ᵐ y ∂uniform, x ≠ y
    rw [ae_iff]
    simp [uniform]
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · exact .of_forall fun _ _ => hij
  · exact ((ticket_pair_time h hij).quasiMeasurePreserving.ae hne).mono
      fun _ h' he => (h' he).elim

theorem times_distinct (h : G.bounded B) :
    ∀ᵐ ω ∂G.sample, Set.InjOn Prod.fst (G.events ω) := by
  filter_upwards [ticket_times_distinct h] with ω hω e he b hb heq
  obtain ⟨i,_,rfl⟩ := mem_events.mp he
  obtain ⟨j,_,rfl⟩ := mem_events.mp hb
  exact congrArg (readEvent ω) (hω heq)

end Sharp.Game
