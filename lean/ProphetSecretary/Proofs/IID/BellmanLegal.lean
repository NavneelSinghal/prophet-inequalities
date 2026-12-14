module

public import ProphetSecretary.Proofs.IID.BellmanVerify

/-! Legal decisions and identification of the continuation values. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Ranked
open Game

variable {I : Ranked} {s : ℝ} {v w : ℝ → ℝ} {q : Bool} {r : Policy}

private theorem history_meas (G : Game) {e : Sample → Event} (he : Measurable e) :
    MeasurableSet {z : Sample | ∃ b ∈ {a ∈ G.events z | a.1 < (e z).1}, source b = 1} := by
  have heq (z : Sample) :
      (∃ b ∈ {a ∈ G.events z | a.1 < (e z).1}, source b = 1) ↔
      0 ∈ G.active ∧ (z.1 0).1 < (e z).1 := by
    constructor
    · rintro ⟨_,⟨⟨i,hi,rfl⟩|⟨p,hp,rfl⟩,ht⟩,hb⟩
      · have : i = 0 := Nat.succ.inj hb
        subst i
        exact ⟨hi,ht⟩
      · simp [source] at hb
    · exact fun hz => ⟨_,⟨Or.inl ⟨0,hz.1,rfl⟩,hz.2⟩,rfl⟩
  simp_rw [heq]
  by_cases ha : 0 ∈ G.active
  · simp only [ha,true_and]
    exact measurableSet_lt ((measurable_pi_apply 0).comp measurable_fst).fst he.fst
  · simp [ha]

theorem rule_legal (h : I.equations v w) (hs : s ∈ Ioc (0:ℝ) 1) (q : Bool) :
    (I.phase q s).Legal (I.rule v w s q) := by
  let G := I.phase q s
  apply legal_of_decisions
  · intro e he
    let x := fun z => s * remaining (e z)
    have hx : Measurable x := by unfold x remaining; fun_prop
    have hu (z : Sample) : x z ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg hs.1.le (le_max_left _ _),
        (mul_le_of_le_one_right hs.1.le
          (max_le zero_le_one (min_le_left _ _))).trans hs.2⟩
    have hv := measurable_comp_unit (I.cont h).1 hx hu
    have hw := measurable_comp_unit (I.cont h).2 hx hu
    have hU : Measurable (fun z => if x z = 0 then I.U 0 else w (x z)/x z) :=
      Measurable.ite (measurableSet_eq_fun hx measurable_const) measurable_const (hw.div hx)
    have hh := history_meas G he
    have hq : MeasurableSet {z : Sample | q = true ∧
        ¬∃ b ∈ {a ∈ G.events z | a.1 < (e z).1}, source b = 1} :=
      (measurableSet_eq_fun measurable_const measurable_const).inter hh.compl
    have hm : Measurable (fun z : Sample =>
        I.rule v w s q 0 {a ∈ G.events z | a.1 < (e z).1} (e z)) := by
      unfold rule
      exact Measurable.ite (measurableSet_eq_fun he.snd.fst measurable_const)
        (measurableSet_setOfPred.mp (measurableSet_le (Measurable.ite hq hU hv) he.snd.snd))
        (measurableSet_setOfPred.mp (measurableSet_le hv measurable_const))
    exact measurable_snd ((G.measurable_event he).inter (measurableSet_setOfPred.mpr hm))
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (I.phase_finite q s)] with z hz hn
  have hf : (G.candidates (I.rule v w s q) z).Finite := hz.subset (fun _ hx => hx.1)
  obtain ⟨e,he,hmin⟩ := exists_min_image _ Prod.fst hf hn
  exact ⟨e,he,hmin⟩

theorem phase_exact (h : I.equations v w) (hs : s ∈ Ioc (0:ℝ) 1) (q : Bool) :
    (I.phase q s).V = I.target v w s q ∧
      (I.phase q s).Legal (I.rule v w s q) ∧
      (I.phase q s).value (I.rule v w s q) = (I.phase q s).V := by
  have hr := rule_legal h hs q
  have he := (verify h hs hr).2 rfl
  have hu : ∀ r, (I.phase q s).Legal r → (I.phase q s).value r ≤ I.target v w s q :=
    fun r hr => (verify h hs hr).1
  have hv : (I.phase q s).V = I.target v w s q := by
    unfold Game.V
    have hh : I.target v w s q ∈ {x | ∃ r, (I.phase q s).Legal r ∧ x = (I.phase q s).value r} :=
      ⟨_,hr,he.symm⟩
    have hub : I.target v w s q ∈ upperBounds {x | ∃ r, (I.phase q s).Legal r ∧
        x = (I.phase q s).value r} := by
      rintro _ ⟨r,hr,rfl⟩
      exact hu r hr
    exact le_antisymm (csSup_le ⟨_,hh⟩ hub) (le_csSup ⟨_,hub⟩ hh)
  exact ⟨hv,hr,he.trans hv.symm⟩

theorem V_at_zero (I : Ranked) : I.V 0 = 0 := by
  let G := I.phase false 0
  have hb : G.bounded 0 := by
    simp [G,phase,game,restricted,Game.subset,bounded,intensity]
  change G.V = 0
  simpa [G,phase,game,restricted,Game.subset] using
    le_antisymm (V_upper hb) (show (0:ℝ) + G.J + |G.bonus| ≤ G.V by
      simpa [G,phase,game,restricted,Game.subset] using wait_le_V hb)

theorem VU (h : I.equations v w) (hs : s ∈ Ioc (0:ℝ) 1) :
    I.V s = v s ∧ I.U s = w s/s :=
  ⟨(phase_exact h hs false).1,(phase_exact h hs true).1⟩

theorem VW (h : I.equations v w) :
    EqOn I.V v (Icc 0 1) ∧ EqOn I.W w (Icc 0 1) := by
  constructor
  · intro s hs
    rcases hs.1.eq_or_lt with he|he
    · subst s; exact I.V_at_zero.trans h.1.symm
    · exact (VU h ⟨he,hs.2⟩).1
  · intro s hs
    rcases hs.1.eq_or_lt with he|he
    · subst s; simp [W,h.2.1]
    · rw [W,(VU h ⟨he,hs.2⟩).2,mul_div_cancel₀ _ he.ne']

end Sharp.IID.Ranked
