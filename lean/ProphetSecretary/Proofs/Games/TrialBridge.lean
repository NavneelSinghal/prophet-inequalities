module

public import ProphetSecretary.Proofs.Games.TrialField
import ProphetSecretary.Proofs.Games.TrialObs
import ProphetSecretary.Proofs.Games.Pending

/-! Identify the test-clock integral with the trial payoff. The withheld
source is absent from the sample of offers but stays in the decision price.
The test clock almost surely differs from every label clock. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow Next

variable {G R F : Game} {A : State} {B : ℝ} {j : ℕ} {g : ℝ → ℝ}

private theorem meas_v (h : regular G B) (S : State) :
    Measurable fun t => G.v S (max 0 (min 1 t)) := by
  have he : G.active ∩ {i ∈ G.active | i ∈ S} = G.active ∩ ↑S := by
    ext i
    simp
  have hm := (Cut.measurable_v h.1 h.2.1).comp
    ((measurable_const (a:=fun i => i ∈ S)).prodMk (measurable_id (α:=ℝ)))
  simpa only [Function.comp_def,id_eq,Game.v,Game.subset,he] using hm

private def others (R : Game) (j : ℕ) (w : Sample) :=
  {e ∈ R.events w | j = 0 ∨ source e ≠ j}

private theorem project_events (ha : R.active = G.active) (j : ℕ) (w : Sample) :
    (G.without j).events (Game.Pending.project (G.without j).active w) = others R j w := by
  have hs : (G.without j).active ⊆ G.active := fun _ hi => hi.1
  refine (Game.Pending.events_project hs w).symm.trans ?_
  have he : R.events w = G.events w := by rw [Game.events,Game.events,ha]
  rw [others,he]
  ext e
  simp only [mem_ofPred_eq]
  refine and_congr_right fun h => ?_
  rcases h with ⟨i,hi,rfl⟩|⟨p,hp,rfl⟩
  · simp only [Game.Pending.keep,Game.without,source,Nat.succ_ne_zero,false_or,
      Nat.add_sub_cancel,mem_ofPred_eq,hi,true_and]
    exact ⟨Or.inr,fun h => h.elim (fun h => h.symm ▸ Nat.succ_ne_zero i) id⟩
  · simp [Game.Pending.keep,source,or_iff_not_imp_left]
    exact fun h => Ne.symm h

private theorem seen_iff (hA : (A : Set ℕ) = (R.without j).active) (w : Sample)
    (t : ℝ) (i : ℕ) :
    i ∈ seen A (others R j w) t ↔ (i ∈ R.active ∧ i+1 ≠ j) ∧ t ≤ (w.1 i).1 := by
  rw [seen,Finset.mem_filter,← Finset.mem_coe,hA]
  refine and_congr_right fun hi => ?_
  constructor
  · intro h
    exact le_of_not_gt fun ht => h _ ⟨Or.inl ⟨i,hi.1,rfl⟩,Or.inr hi.2⟩ ht rfl
  · rintro ht _ ⟨⟨k,hk,rfl⟩|⟨p,hp,rfl⟩,_⟩ he heq
    · have hki : k = i := Nat.succ.inj heq
      subst k
      exact ht.not_gt he
    · exact Nat.succ_ne_zero i heq.symm

private theorem price_eq (hA : (A : Set ℕ) = (R.without j).active) {w : Sample}
    {e : Event} (he : e ∈ others R j w) :
    price R j (drop (seen A (others R j w) e.1) (source e)) (1*(1-e.1)) =
      R.price {b ∈ others R j w | b.1 < e.1} e := by
  rw [price,one_mul,others,R.withheld_price]
  have hs : R.active ∩ ↑(plus j (drop (seen A (others R j w) e.1) (source e))) =
      R.active ∩ {i ∈ R.active | i+1 ≠ source e ∧ (i+1 = j ∨ e.1 ≤ (w.1 i).1)} := by
    ext i
    have hj := he.2
    cases j with
    | zero =>
      simp only [mem_inter_iff,Finset.mem_coe,plus,drop,Finset.mem_filter,
        seen_iff hA,mem_ofPred_eq,Nat.succ_ne_zero,ne_eq]
      tauto
    | succ k =>
      simp only [mem_inter_iff,Finset.mem_coe,plus,Finset.mem_insert,drop,
        Finset.mem_filter,seen_iff hA,mem_ofPred_eq,Nat.succ_inj,ne_eq]
      grind
  unfold others at hs
  simp only [Game.v,Game.subset,hs,remaining]

private theorem alive_iff (hA : (A : Set ℕ) = (R.without j).active) (w : Sample)
    (t : ℝ) : alive (price R j) A 1 (others R j w) t ↔ R.H j t w := by
  constructor
  · rintro h e ⟨he,hp⟩
    exact le_of_not_gt fun ht => hp.not_ge ((price_eq hA (w:=w) (e:=e) he) ▸ h e he ht)
  · intro h e he ht
    rw [price_eq hA he]
    exact le_of_not_gt fun hp => ht.not_ge (h e ⟨he,hp⟩)

private theorem test_eq (hb : F.active = R.active)
    (hA : (A : Set ℕ) = (R.without j).active) (g : ℝ → ℝ) (w : Sample) :
    test (price R j) (fee F g) A 1 (others R j w) =
      ∫ t, if R.H j t w then g (F.W j t w) else 0 ∂uniform := by
  have hne : ∀ᵐ t ∂uniform, ∀ i, t ≠ (w.1 i).1 := by
    refine ae_all_iff.mpr fun i => ?_
    simp only [ae_iff,ne_eq,not_not]
    unfold uniform
    exact measure_singleton _
  apply integral_congr_ae
  filter_upwards [hne,show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from
    ae_restrict_mem measurableSet_Ioc] with t ht ht'
  have hs : (seen A (others R j w) t : Set ℕ) = (F.without j).pending w t := by
    ext i
    rw [Finset.mem_coe,seen_iff hA,Game.pending,Game.without,hb]
    exact and_congr_right fun _ => ⟨fun h => h.lt_of_ne (ht i),le_of_lt⟩
  simp only [reward,alive_iff hA,fee,one_mul,min_eq_right (sub_le_self 1 ht'.1.le),
    max_eq_right (sub_nonneg.mpr ht'.2),hs,Game.W]

theorem value_eq_pay (h : regular G B) (hr : regular R B) (hf : regular F B)
    (ha : R.active = G.active) (hb : F.active = G.active)
    (hA : (A : Set ℕ) = (G.without j).active) (hg : Continuous g) :
    value G (price R j) (fee F g) A 1 = pay G R F j g := by
  let L := G.without j
  have hs : (G.without j).active ⊆ G.active := fun _ hi => hi.1
  have he : G.subset A 1 = L := by
    simp only [Game.subset,hA,inter_eq_self_of_subset_right hs,ENNReal.ofReal_one,
      one_smul,one_mul]
    rfl
  have hA' : (A : Set ℕ) = (R.without j).active := by
    simp only [hA,Game.without,ha]
  have hp : ∀ S, Measurable (price R j S) := fun S => meas_v hr (plus j S)
  have hq : ∀ S, Measurable (fee F g S) := fun S => hg.measurable.comp (meas_v hf S)
  have hm : Measurable (fun w => test (price R j) (fee F g) A 1 (L.events w)) := by
    unfold test
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact (reward_meas L A 1 hp hq measurable_fst measurable_snd).stronglyMeasurable
  obtain ⟨ρ,_,h₁,h₂,heq⟩ := law_coupling (Game.bounded_without h.1 j) h.2.2.2.1
  have mp : MeasurePreserving (Game.Pending.project L.active) G.sample L.sample :=
    Game.Pending.project_map h.1 hs
  rw [value,one_mul,expTest,he,← Game.integral_pull h₂ (obs_test L A 1 hp hq)]
  refine Eq.trans ?_ ((Game.integral_pull h₁ hm).trans ?_)
  · exact integral_congr_ae (heq.mono fun w hw => congrArg (test (price R j) (fee F g) A 1) hw.symm)
  rw [← Game.integral_pull mp hm,pay]
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  dsimp only [L]
  rw [project_events ha]
  exact test_eq (hb.trans ha.symm) hA' g w

end Sharp.PS.Trial
