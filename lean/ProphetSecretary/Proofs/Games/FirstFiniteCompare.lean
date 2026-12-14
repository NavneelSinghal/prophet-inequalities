module

public import ProphetSecretary.Proofs.Games.NextMax

/-! Compare the first positive rule with the maximizing rule at a first
arrival in ps/cap.tex, Lemma lem:first. The comparison only has to hold
for amounts in the support of each source. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.First.FiniteStep
open Game Next

variable {G : Game} {B d K : ℝ} {e : Event} {n : ℕ}

theorem compare_marks (h : G.bounded B) (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    {f g : Test} (hf : Obs G f) (hg : Obs G g) (h0 : f ∅ ≤ g ∅)
    (hm : ∀ j ∈ G.indices, ∀ᵐ y ∂G.marks j, y = 0 ∨ d ≤ y)
    (hu : ∀ e : Event, source e ∈ G.indices → e.1 ∈ Ioo (0:ℝ) 1 →
      (amount e = 0 ∨ d ≤ amount e) → post G f e ≤ post G g e) :
    mean G f ≤ mean G g := by
  have hp (e : Event) (he : source e ∈ G.indices) (ht : e.1 ∈ Ioo (0:ℝ) 1)
      (hx : amount e = 0 ∨ d ≤ amount e) :
      onAfter (G.without (source e)) f e ≤ onAfter (G.without (source e)) g e := by
    obtain ⟨a,hs⟩ := after_formula (Next.bounded_without h (source e))
      (ha.subset (fun _ hi => hi.1)) hν (e:=e) ⟨ht.1.le,ht.2⟩
    rw [hs f (obs_insert hf he),hs g (obs_insert hg he)]
    have heq (w : Draw) : offers (G.without (source e)) w = offers (rest G e) w := by
      simp [offers,rest,Game.subset]
    have hl : Next.law (future (G.without (source e)) e.1) = Next.law (rest G e) := by
      simp [Next.law,rest,Game.subset,future]
    simp_rw [heq,hl]
    exact mul_le_mul_right (hu e he ht hx) _
  have earliest (j : ℕ) (hj : j ∈ G.indices) :
      earliestPart G f j ≤ earliestPart G g j := by
    have ht : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
      rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
      Measure.quasiMeasurePreserving_snd.ae (hm j hj)] with a ha' hx
    exact hp (point j a) hj ha' hx
  rw [split_mean h ha hν hf,split_mean h ha hν hg]
  refine add_le_add (add_le_add (lintegral_mono fun w => ?_)
    (earliest 0 (mem_insert _ _))) (Finset.sum_le_sum fun i hi =>
      earliest _ (Or.inr ⟨i,ha.mem_toFinset.mp hi,rfl⟩))
  split <;> first | exact h0 | exact le_rfl

def bound (G : Game) (K : ℝ) (n : ℕ) : Test :=
  fun E => Next.reward G firstPositive 0 E + allowance K n E

theorem bound_obs (hl : G.Legal firstPositive) (K : ℝ) (n : ℕ) :
    Obs G (bound G K n) :=
  Measurable.add (obs_reward hl 0) (obs_allowance G K n)

theorem mean_bound (G : Game) (K : ℝ) (n : ℕ) :
    mean G (bound G K n) = mean G (Next.reward G firstPositive 0) + mean G (allowance K n) :=
  lintegral_add_right _ (obs_allowance G K n)

theorem first_mean (h : G.bounded B) (hb : G.bonus = 0) (hν : G.ν univ < ⊤)
    (hl : G.Legal firstPositive) :
    mean G (Next.reward G firstPositive 0) = ENNReal.ofReal (G.value firstPositive) := by
  rw [ofReal_value h hb hν hl]
  have he (u : ℝ) : Next.reward G firstPositive u = Next.reward G firstPositive 0 := rfl
  simp_rw [he,lintegral_const,measure_univ,mul_one]

theorem post_bound (h : G.bounded B) (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    (ht : e.1 ∈ Ioo (0:ℝ) 1) (K : ℝ) (n : ℕ) :
    post G (bound G K (n+1)) e =
      post G (Next.reward G firstPositive 0) e + mean (rest G e) (allowance K n) := by
  unfold post mean
  rw [← lintegral_add_right _ (obs_allowance _ _ _)]
  apply lintegral_congr_ae
  filter_upwards [draw_ae (bounded_rest h ht) (rate_rest hν e)] with w hw
  simp only [bound,allowance,card_insert ht (offers_finite (finite_rest ha e) w)
    (fun a ha => (hw a ha).1),Nat.succ_lt_succ_iff]

theorem post_zero (h : G.bounded B) (hb : G.bonus = 0) (hν : G.ν univ < ⊤)
    (ht : e.1 ∈ Ioo (0:ℝ) 1) (hx : amount e = 0) :
    post G (Next.reward G firstPositive 0) e =
      ENNReal.ofReal (G.J*e.1) + mean (rest G e) (Next.reward (rest G e) firstPositive 0) := by
  rw [post_reject h hb hν ht (show ¬firstPositive 0 ∅ e from not_lt.mpr hx.le)]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [draw_ae (bounded_rest h ht) (rate_rest hν e)] with w hw
  have he : eligible (follows e firstPositive) 0 (offers (rest G e) w) =
      eligible firstPositive 0 (offers (rest G e) w) := by
    ext a
    refine and_congr_right fun ha => ?_
    exact and_iff_right (hw a ha).1.1
  rw [Next.reward,Next.reward,he]

/-- At a positive amount the first rule takes at least d. At a zero it
continues. In both cases the remaining allowance covers the error in
the continuation value. -/
theorem post_compare (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (ha : G.active.Finite) (hν : G.ν univ < ⊤) (hd : 0 ≤ d)
    (ht : e.1 ∈ Ioo (0:ℝ) 1) (hx : amount e = 0 ∨ d ≤ amount e)
    (hw : mean (rest G e) (Next.reward (rest G e) firstPositive 0) ≤ ENNReal.ofReal d)
    (ih : ENNReal.ofReal (rest G e).V ≤ mean (rest G e) (bound (rest G e) K n)) :
    post G (Next.reward G G.optimal 0) e ≤ post G (bound G K (n+1)) e := by
  have hn : 0 ≤ amount e := hx.elim (fun h => h.ge) (fun h => hd.trans h)
  rw [post_max h hb hJ hν ht hn,ENNReal.ofReal_add (mul_nonneg h.2.1 ht.1.le)
    (le_max_of_le_left hn),ENNReal.ofReal_max,post_bound h ha hν ht]
  rw [mean_bound] at ih
  rcases eq_or_lt_of_le hn with hz|hp
  · rw [post_zero h hb hν ht hz.symm,add_assoc,← hz,ENNReal.ofReal_zero,
      max_eq_right zero_le]
    exact add_le_add le_rfl ih
  · have htake : firstPositive 0 ∅ e := hp
    rw [post_take h hb hν ht hn htake,add_assoc]
    have he := ENNReal.ofReal_le_ofReal (hx.resolve_left hp.ne')
    exact add_le_add le_rfl (max_le (le_add_right le_rfl) (ih.trans (add_le_add
      (hw.trans he) le_rfl)))

theorem initial (h : G.bounded B) (hb : G.bonus = 0) (ha : G.active.Finite)
    (hν : G.ν univ < ⊤) (hK : B + G.J ≤ K) :
    ENNReal.ofReal G.V ≤ mean G (bound G K 0) := by
  refine V_le_of_mean h hb hν fun r _ u => lintegral_mono_ae ?_
  filter_upwards [draw_ae h hν] with w hw
  rcases (offers G w).eq_empty_or_nonempty with he | he
  · simp [he,bound,allowance,Next.reward,eligible]
  have hp := (Set.ncard_pos (offers_finite ha w)).mpr he
  rw [bound,allowance,ite_eq_left hp]
  refine le_trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hK)) le_add_self
  unfold first
  split_ifs with hu
  · have hm := (hw _ hu.exists.choose_spec.1.1).2.2
    rw [score,hb,zero_mul,add_zero]
    exact add_le_add hm (mul_le_of_le_one_right h.2.1 (min_le_left _ _))
  · rw [score_expiry,hb,add_zero]
    exact le_add_of_nonneg_left h.1

end Sharp.PS.First.FiniteStep
