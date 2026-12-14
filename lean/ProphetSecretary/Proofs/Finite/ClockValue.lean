module

public import ProphetSecretary.Proofs.Finite.ClockRule
import Mathlib.Tactic.Linarith

/-! Independent clocks versus a uniform permutation. This comparison is
used for both the unrestricted game and the restricted stream limit. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical ENNReal Sharp.Cloud

namespace Sharp.PS.Clocks

open Sharp.PS.Finite

variable {n : ℕ} {a : Fin n ↪ ℕ} {X : Family n} {G : Game} {B : ℝ} {r : Policy}

def corresponds (a : Fin n ↪ ℕ) (r : Policy) (t : Fin n → ℝ) (r' : Rule n) :=
  ∀ (σ : Order n) (i : Fin n) (x : Fin n → ℝ) (u : ℝ),
    take r' σ i (x,u) ↔ offerAt a t x σ i ∈ eligible r u (points a (assign t σ) x)

theorem payoff_eq (hr : Realizes G X a) (hj : G.J = 0) (hb : G.bonus = 0)
    {t : Fin n → ℝ} (ht : StrictMono t) {r' : Rule n} (hc : corresponds a r t r')
    (σ : Order n) : (∫ x, ∫ u, result G a r (assign t σ) x u ∂uniform ∂Measure.pi X) =
    payoff X r' σ := by
  apply integral_congr_ae
  refine Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only [result,Game.play,Game.score]
  rw [encode_events hr, hj,hb,zero_mul,zero_mul,add_zero,add_zero]
  exact (reward_eq ht σ x u r' (fun i => hc σ i x u)).symm

theorem comparison (h : G.bounded B) (hr : Realizes G X a)
    (hj : G.J = 0) (hb : G.bonus = 0) (ho : ∀ i, Offer (X i)) (hl : G.Legal r) :
    G.value r ≤ secretary X ∧
    ((∀ t, StrictMono t → corresponds a r t (greedy X)) → G.value r = secretary X) := by
  have : IsProbabilityMeasure (clocks n) := by unfold clocks; infer_instance
  let f := fun t => ∫ x, ∫ u, result G a r t x u ∂uniform ∂Measure.pi X
  have hh := integral_score h hr ho hl
  let F := fun t => ∑ σ : Order n, f (assign (t ∘ Tuple.sort t) σ)
  have he : (Fintype.card (Order n) : ℝ) * G.value r = ∫ t, F t ∂clocks n :=
    hh.1 ▸ integral_sorted f hh.2
  have hi : Integrable F (clocks n) := by
    unfold F
    simp_rw [← sum_sorted]
    exact integrable_finsetSum _ (fun σ _ => (assign_preserves σ).integrable_comp_of_integrable hh.2)
  have hcard : 0 < (Fintype.card (Order n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsort (t : Fin n → ℝ) (ht : Function.Injective t) : StrictMono (t ∘ Tuple.sort t) :=
    (Tuple.monotone_sort t).strictMono_of_injective (ht.comp (Tuple.sort t).injective)
  have ident (t : Fin n → ℝ) (ht : Function.Injective t) (r' : Rule n)
      (hc : corresponds a r (t ∘ Tuple.sort t) r') : F t = total X r' n := by
    rw [total_end X r' ho]
    exact Finset.sum_congr rfl fun σ _ => payoff_eq hr hj hb (hsort t ht) hc σ
  rw [secretary_eq X ho]
  let K := (Fintype.card (Order n) : ℝ) * bellman X Finset.univ
  have hK : (∫ _t, K ∂clocks n) = K := by simp
  constructor
  · apply (mul_le_mul_iff_right₀ hcard).mp
    rw [he]
    refine le_trans (integral_mono_ae hi (integrable_const K) ?_) hK.le
    filter_upwards [distinct n] with t ht
    let r' := prefixRule hl a (t ∘ Tuple.sort t)
    have hc : corresponds a r (t ∘ Tuple.sort t) r' := prefix_take_iff hr hl (hsort t ht)
    rw [ident t ht r' hc]
    exact (total_bound X r' ho n le_rfl).1.trans_eq (total_zero X r' ho)
  · intro hc
    apply mul_left_cancel₀ hcard.ne'
    rw [he]
    refine Eq.trans (integral_congr_ae ?_) hK
    filter_upwards [distinct n] with t ht
    rw [ident t ht (greedy X) (hc _ (hsort t ht)),(total_bound X _ ho n le_rfl).2 rfl,
      total_zero X _ ho]


def unused (a : Fin n ↪ ℕ) (H : Set Event) : Finset (Fin n) :=
  Finset.univ.filter fun k => ∀ b ∈ H, source b ≠ a k + 1

def optimalRule (X : Family n) (a : Fin n ↪ ℕ) : Policy :=
  fun _ H e => ∃ j, source e = a j + 1 ∧ bellman X ((unused a H).erase j) ≤ amount e

theorem unused_actual (hr : Realizes G X a) (ω : Sample) (t : ℝ) :
    unused a {b ∈ G.events ω | b.1 < t} = Finset.univ.filter fun k => t ≤ (ω.1 (a k)).1 := by
  ext k
  simp only [unused,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro hn
    have ha : a k ∈ G.active := hr.active.symm ▸ ⟨k,rfl⟩
    exact le_of_not_gt fun h => hn _ ⟨Or.inl ⟨_,ha,rfl⟩,h⟩ rfl
  · rintro ht _ ⟨⟨j,hj,rfl⟩|⟨p,hp,rfl⟩,hlt⟩ he
    · have hje : j = a k := Nat.succ.inj he
      subst j
      exact ht.not_gt hlt
    · exact Nat.zero_ne_add_one _ he

theorem measurable_unused (hr : Realizes G X a) {f : Sample → ℝ} (hf : Measurable f) :
    Measurable (fun ω => unused a {b ∈ G.events ω | b.1 < f ω}) := by
  let pick : (Fin n → Bool) → Finset (Fin n) := fun b => Finset.univ.filter (fun k => b k)
  let flags := fun (ω : Sample) (k : Fin n) => if f ω ≤ (ω.1 (a k)).1 then true else false
  have hm : Measurable flags := by
    refine Measurable.of_eval fun k => Measurable.ite (measurableSet_le hf ?_)
      measurable_const measurable_const
    fun_prop
  have he : (fun ω => unused a {b ∈ G.events ω | b.1 < f ω}) = pick ∘ flags := by
    funext ω
    rw [unused_actual hr]
    ext i
    simp [pick,flags]
  rw [he]
  exact (measurable_of_finite pick).comp hm

theorem optimal_legal (h : G.bounded B) (hr : Realizes G X a) :
    G.Legal (optimalRule X a) := by
  have := Game.sample_prob h
  apply Game.legal_of_decisions
  · intro e he
    have hp := measurable_unused hr he.fst
    have hm : MeasurableSet {ω | e ω ∈ eligible (optimalRule X a) 0 (G.events ω)} := by
      change MeasurableSet ({ω | e ω ∈ G.events ω} ∩
        {ω | ∃ j, source (e ω) = a j + 1 ∧ bellman X
          ((unused a {b ∈ G.events ω | b.1 < (e ω).1}).erase j) ≤ amount (e ω)})
      refine (G.measurable_event he).inter ?_
      rw [measurableSet_setOfPred]
      refine Measurable.exists fun j => Measurable.and ?_ ?_
      · exact measurableSet_setOfPred.mp (measurableSet_eq_fun he.snd.fst measurable_const)
      · exact measurableSet_setOfPred.mp (measurableSet_le
          ((measurable_of_finite fun S : Finset (Fin n) => bellman X (S.erase j)).comp hp) he.snd.snd)
    exact measurable_snd hm
  · filter_upwards [(measurePreserving_snd (μ := uniform)).quasiMeasurePreserving.ae
      (empty_stream h hr.stream)] with z hz hne
    have hf : (G.events z.2).Finite := by
      rw [events_eq hr _ hz]
      exact finite_range _
    obtain ⟨e,he,hl⟩ := exists_min_image (G.candidates (optimalRule X a) z) Prod.fst
      (hf.subset fun _ he => he.1) hne
    exact ⟨e,he,hl⟩



theorem unused_sorted (a : Fin n ↪ ℕ) {t : Fin n → ℝ} (ht : StrictMono t)
    (x : Fin n → ℝ) (σ : Order n) (i : Fin n) :
    unused a {b ∈ points a (assign t σ) x | b.1 < t i} = unseen σ i.val := by
  rw [points_eq]
  ext j
  obtain ⟨k,rfl⟩ := σ.surjective j
  simp only [unused, Finset.mem_filter,Finset.mem_univ,true_and,mem_unseen]
  constructor
  · intro hn
    exact le_of_not_gt fun h => hn _ ⟨⟨k,rfl⟩,ht h⟩ rfl
  · rintro hk _ ⟨⟨l,rfl⟩,hlt⟩ he
    have hlk : l = k := σ.injective (a.injective (Nat.succ.inj he))
    subst l
    exact (ht.monotone (show i ≤ k from hk)).not_gt hlt

theorem optimal_corresponds (X : Family n) (a : Fin n ↪ ℕ) (t : Fin n → ℝ) (ht : StrictMono t) :
    corresponds a (optimalRule X a) t (greedy X) := by
  intro σ i x u
  change (if rejectValue X i.val ((fun j => (history σ i (x,u) j).1), σ i) ≤ x (σ i)
    then true else false) = true ↔ _
  rw [reject_eq]
  change _ ↔ offerAt a t x σ i ∈ points a (assign t σ) x ∧
    ∃ j, a (σ i) + 1 = a j + 1 ∧ bellman X
      ((unused a {b ∈ points a (assign t σ) x | b.1 < t i}).erase j) ≤ x (σ i)
  rw [unused_sorted a ht, and_iff_right (mem_points ..)]
  simp [a.injective.eq_iff,after]
  by_cases hp : bellman X ((unseen σ i.val).erase (σ i)) ≤ x (σ i) <;> simp [hp]

/-- With no stream or running reward, the arbitrary numerical clock times
convey no advantage. Equality holds for the Bellman rule. -/
theorem value_eq (h : G.bounded B) (hr : Realizes G X a)
    (hj : G.J = 0) (hb : G.bonus = 0) (ho : ∀ i, Offer (X i)) : G.V = secretary X := by
  have hl := optimal_legal h hr
  apply le_antisymm
  · refine csSup_le ⟨_,_,hl,rfl⟩ ?_
    rintro _ ⟨r,hleg,rfl⟩
    exact (comparison h hr hj hb ho hleg).1
  · exact ((comparison h hr hj hb ho hl).2 (optimal_corresponds X a)).symm.le.trans
      (Game.value_le_V h hl)


end Sharp.PS.Clocks
