module

public import ProphetSecretary.Proofs.Prices.OrdinaryZPay
public import ProphetSecretary.Proofs.Prices.OrdinaryZProduct

/-! One interval on the test clock, ran.tex:966–973. The zero threshold
leaves the trial eligible for payment until the next positive observation.
Time u is the fraction of this interval's initial horizon still remaining. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.OrdinaryZ
open PS PS.Flow PS.Trial

variable {E : Normal} {G : Game} {B Z ξ t : ℝ} {S : State}

private theorem clocks_ne (h : G.bounded B) (t : ℝ) :
    ∀ᵐ w ∂G.sample, ∀ i, t ≠ (w.1 i).1 := by
  have := Game.clocks_prob h
  have := Game.batches_prob h
  refine ae_all_iff.mpr fun i => ?_
  have hp : MeasurePreserving (fun w : Sample => (w.1 i).1) G.sample uniform :=
    (Game.clock_fst h i).comp ((measurePreserving_eval_infinitePi G.clocks i).comp
      (measurePreserving_fst (ν := Measure.infinitePi G.batches)))
  exact hp.quasiMeasurePreserving.ae
    (show ∀ᵐ u ∂uniform, t ≠ u by rw [ae_iff]; simp [uniform])

private theorem state_eq (ha : G.active = (S:Set ℕ)) (w : Sample)
    (ht : ∀ i, t ≠ (w.1 i).1) :
    (seen S (G.events w) t : Set ℕ) = G.pending w t := by
  ext i
  rw [Finset.mem_coe,seen,Finset.mem_filter,Game.pending,mem_ofPred_eq,ha,Finset.mem_coe]
  refine and_congr_right fun hi => ⟨fun h => ?_,?_⟩
  · have hm : i ∈ G.active := ha.symm ▸ (show i ∈ (S:Set ℕ) from hi)
    exact (le_of_not_gt fun hu => h _ (.inl ⟨i,hm,rfl⟩) hu rfl).lt_of_ne (ht i)
  · rintro ht _ (⟨k,_,rfl⟩|⟨p,_,rfl⟩) he heq
    · have hki : k = i := Nat.succ.inj heq
      subst k
      exact ht.not_ge he.le
    · exact Nat.succ_ne_zero i heq.symm

private theorem active_eq (G : Game) (w : Sample) (t ξ : ℝ) (S : State) :
    alive 0 S ξ (G.events w) t ↔ w ∈ First.reach G t := by
  constructor
  · intro h e he hp
    exact le_of_not_gt fun ht => hp.not_ge (h e he ht)
  · intro h e he ht
    exact le_of_not_gt fun hp => ht.not_ge (h e he hp)

/-- Conditional weight of no earlier positive offer times net trial payment. -/
def weighted (E : Normal) (Z : ℝ) (S : State) (ξ u : ℝ) (w : Sample) :=
  let G := E.G.subset S ξ
  let x := E.G.v (G.pending w (1-u)) (ξ*u)
  exp (-((1-u)*G.ν.real univ)) *
    (∏ i ∈ S, if 1-u < (w.1 i).1 then 1 else (G.law i).real {0}) *
      (pos (E.a-x) - Z*ind (x < E.a))

private theorem fixed_clock (h : regular E.G B) (hS : (S : Set ℕ) ⊆ E.G.active)
    (h₀ : 0 ∉ S) (hξ : ξ ∈ Ioc 0 1) (Z : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    let G := E.G.subset S ξ
    (∫ w, Trial.reward 0 (charge E Z) S ξ (G.events w) t ∂G.sample) =
      ∫ w, weighted E Z S ξ (1-t) w ∂G.sample := by
  intro G
  let f (A : Set ℕ) := pos (E.a-E.G.v A (ξ*(1-t))) - Z*ind (E.G.v A (ξ*(1-t)) < E.a)
  have hg := regular_subset h S hξ
  have ha := active_subset hS ξ
  refine Eq.trans ?_ ((reach_pending hg ha ht f).trans ?_)
  · apply integral_congr_ae
    filter_upwards [clocks_ne hg.1 t] with w hw
    have hu := rem_mem hξ (Ioo_subset_Ioc_self ht)
    have hn : 0 ∉ seen S (G.events w) t := fun hh => h₀ (Finset.mem_filter.mp hh).1
    have hs : (seen S (G.events w) t : Set ℕ) = G.pending w t := state_eq ha w hw
    simp only [Trial.reward,active_eq,charge,Trial.price,plus,hn,hs,
      min_eq_right hu.2,max_eq_right hu.1,not_false_eq_true,and_true,f]
    rfl
  · simp only [weighted,sub_sub_cancel,G,f]

theorem single_clock (h : regular E.G B) (hS : (S : Set ℕ) ⊆ E.G.active)
    (h₀ : 0 ∉ S) (hξ : ξ ∈ Ioc 0 1) (Z : ℝ) :
    Trial.value E.G 0 (charge E Z) S ξ =
      ξ * ∫ u in (0:ℝ)..1, ∫ w, weighted E Z S ξ u w ∂(E.G.subset S ξ).sample := by
  let G := E.G.subset S ξ
  have hg : regular G B := regular_subset h S hξ
  have := Game.sample_prob hg.1
  let f (w : Sample) (t : ℝ) := Trial.reward 0 (charge E Z) S ξ (G.events w) t
  have hp : ∀ A, Measurable ((0 : Trial.Field) A) := fun _ => measurable_const
  have hi : Integrable (Function.uncurry f) (G.sample.prod uniform) := by
    refine Integrable.of_bound (reward_meas G S ξ hp (charge_meas h Z)
      measurable_fst measurable_snd).aestronglyMeasurable (|E.a|+|Z|) ?_
    have ht : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ht] with z hz
    rw [Real.norm_eq_abs]
    exact reward_bound 0 S hξ (charge_bound h Z) _ hz
  rw [Trial.value,expTest,sample_test hg S ξ hp (charge_meas h Z)]
  congr 1
  change (∫ w, ∫ t, f w t ∂uniform ∂G.sample) = _
  rw [integral_integral_swap hi]
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun u => ∫ w, weighted E Z S ξ u w ∂G.sample) 1
  rw [sub_self,sub_zero] at he
  refine Eq.trans ?_ he
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
    rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  exact ht.mono fun _ hu => fixed_clock h hS h₀ hξ Z hu

end Sharp.Prices.OrdinaryZ
