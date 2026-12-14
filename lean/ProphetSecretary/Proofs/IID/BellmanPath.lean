module

public import ProphetSecretary.Proofs.IID.BellmanPlan
public import ProphetSecretary.Proofs.IID.BellmanMeckeSum

/-! The stream before the anchor does not depend on the time of the
anchor. Postponing it to the last instant identifies this stopping time. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Ranked
open Game

variable {I : Ranked} {b : Batch} {q : Bool} {s t u : ℝ} {e : Event}
  {v w : ℝ → ℝ} {r : Policy}

def Sound (b : Batch) (t : ℝ) :=
  (pointsOf b).InjOn Prod.fst ∧ ∀ a ∈ pointsOf b, a.1 ∈ Ioo (0:ℝ) 1 ∧ a.1 ≠ t

theorem sound_ae (I : Ranked) (s t : ℝ) : ∀ᵐ b ∂batchLaw (I.μ s), Sound b t := by
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  have hu : ∀ᵐ z ∂uniform, z ∈ Ioo (0:ℝ) 1 ∧ z ≠ t := by
    refine Eventually.and ?_ (uniform.ae_ne t)
    rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hp (i j : ℕ) : ∀ᵐ b ∂batchLaw (I.μ s), (b.2 i).1 = (b.2 j).1 → i = j := by
    by_cases hij : i = j
    · exact .of_forall fun _ _ => hij
    let ρ := uniform.prod (normalize (I.μ s))
    have hm : MeasurePreserving (fun b : Batch => (b.2 i,b.2 j)) (batchLaw (I.μ s))
        (ρ.prod ρ) := (pair_infinitePi (fun _ => ρ) hij).comp measurePreserving_snd
    have hn : ∀ᵐ z ∂ρ.prod ρ, z.1.1 ≠ z.2.1 := by
      apply (Measure.ae_prod_iff_ae_ae
        (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst).compl).mpr
      exact .of_forall fun x => Measure.quasiMeasurePreserving_fst.ae
        ((uniform.ae_ne x.1).mono fun _ hx => hx.symm)
    exact (hm.quasiMeasurePreserving.ae hn).mono fun _ hn he => (hn he).elim
  filter_upwards [batch_time_ae (I.μ s) hu,ae_all_iff.mpr (fun i => ae_all_iff.mpr (hp i))]
    with b hb hi
  constructor
  · rintro _ ⟨_,⟨i,_,rfl⟩,rfl⟩ _ ⟨_,⟨j,_,rfl⟩,rfl⟩ he
    rw [hi i j he]
  · rintro _ ⟨_,⟨i,_,rfl⟩,rfl⟩
    exact hb i

theorem Sound.last (hb : Sound b t) : Sound b 1 :=
  ⟨hb.1,fun a ha => ⟨(hb.2 a ha).1,(hb.2 a ha).1.2.ne⟩⟩

theorem Sound.inj (hb : Sound b t) (I : Ranked) (q : Bool) :
    (I.scene q t b).InjOn Prod.fst := by
  cases q with
  | false => exact hb.1
  | true =>
    simp only [scene,ite_true]
    rintro a (rfl|ha) c (rfl|hc) he
    · rfl
    · exact ((hb.2 c hc).2 he.symm).elim
    · exact ((hb.2 a ha).2 he).elim
    · exact hb.1 ha hc he

theorem scene_cases (hb : Sound b t) (I : Ranked) (q : Bool) (r : Policy) (u : ℝ) :
    let E := eligible r u (I.scene q t b)
    (E = ∅ ∧ stop r u (I.scene q t b) = expiry) ∨ firstIn E (stop r u (I.scene q t b)) := by
  have hf : (pointsOf b).Finite := ((finite_Iio b.1).image b.2).image _
  have hf' : (I.scene q t b).Finite := by
    unfold scene
    split <;> [exact hf.insert _; exact hf]
  exact PS.Late.first_cases (hf'.subset (fun _ he => he.1)) ((hb.inj I q).mono fun _ he => he.1)

def pre (I : Ranked) (r : Policy) (u : ℝ) (b : Batch) :=
  elapsed (stop r u (I.scene true 1 b))

theorem pre_mem (I : Ranked) (r : Policy) (u : ℝ) (hb : Sound b t) :
    I.pre r u b ∈ Icc (0:ℝ) 1 := by
  refine ⟨le_min zero_le_one ?_,min_le_left _ _⟩
  rcases scene_cases hb.last I true r u with ⟨_,he⟩|he
  · rw [he]; norm_num [expiry]
  rcases (show stop r u _ ∈ insert ((1:ℝ),1,I.d) (pointsOf b) from he.1.1) with ha|ha
  · rw [ha]; exact zero_le_one
  exact (hb.2 _ ha).1.1.le

theorem before_iff {z : ℝ} (hb : Sound b t) (ht : t ∈ Ioo (0:ℝ) 1) (hz : z ≤ t)
    (I : Ranked) (r : Policy) (u : ℝ) :
    I.pre r u b < z ↔ (stop r u (I.scene true t b)).1 < z := by
  have he (x : ℝ) (hx : z ≤ x) (hb' : Sound b x) :
      (stop r u (I.scene true x b)).1 < z ↔
      ∃ e ∈ eligible r u (pointsOf b), e.1 < z := by
    have hh (e : Event) (he : e.1 < z) :
        e ∈ eligible r u (I.scene true x b) ↔ e ∈ eligible r u (pointsOf b) := by
      have hn : e ≠ (x,1,I.d) := fun h => (he.trans_le hx).ne (congrArg Prod.fst h)
      have hd : {a ∈ I.scene true x b | a.1 < e.1} = {a ∈ pointsOf b | a.1 < e.1} := by
        ext a
        simp only [scene,ite_true,mem_ofPred_eq,mem_insert_iff]
        constructor
        · rintro ⟨rfl|h,h'⟩
          · exact ((he.trans_le hx).asymm h').elim
          · exact ⟨h,h'⟩
        · exact fun h => ⟨Or.inr h.1,h.2⟩
      simp only [eligible,mem_ofPred_eq,hd]
      simp [scene,hn]
    rcases scene_cases hb' I true r u with ⟨hn,he⟩|he
    · rw [he]
      refine iff_of_false (by change ¬ (2:ℝ) < z; linarith [ht.2]) ?_
      rintro ⟨e,hem,het⟩
      have := (hh e het).mpr hem
      rw [hn] at this
      exact this
    exact ⟨fun h => ⟨_,(hh _ h).mp he.1,h⟩,fun ⟨e,hem,het⟩ =>
      (he.2 e ((hh e het).mpr hem)).trans_lt het⟩
  rw [pre,elapsed,min_lt_iff,or_iff_right (hz.trans ht.2.le).not_gt,he 1 (hz.trans ht.2.le) hb.last,he t hz hb]

def quote (I : Ranked) (v w : ℝ → ℝ) (s : ℝ) (q : Bool) (t : ℝ) :=
  (Icc (0:ℝ) 1).indicator (I.priceAt v w s q t)

theorem quote_eq {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    I.quote v w s q t z = I.priceAt v w s q t z :=
  indicator_of_mem hz _

theorem rule_stream (I : Ranked) (v w : ℝ → ℝ) (hs : s ∈ Ioc (0:ℝ) 1)
    (q : Bool) (t u : ℝ) (b : Batch) (z y : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) (hne : z ≠ t) :
    I.rule v w s q u {a ∈ I.scene q t b | a.1 < z} (z,0,y) ↔ I.quote v w s q t z ≤ y := by
  have he : (∃ a ∈ {a ∈ I.scene q t b | a.1 < z}, source a = 1) ↔ q = true ∧ t < z := by
    constructor
    · rintro ⟨a,⟨ha,ht⟩,ha'⟩
      have hh : a ∈ pointsOf b → False := by
        rintro ⟨p,hp,rfl⟩
        simp [source] at ha'
      unfold scene at ha
      split_ifs at ha with hq
      · rw [show t = a.1 from congrArg Prod.fst ((mem_insert_iff.mp ha).resolve_right hh).symm] at *
        exact ⟨hq,ht⟩
      · exact (hh ha).elim
    · rintro ⟨hq,ht⟩
      exact ⟨(t,1,I.d),⟨by simp [scene,hq],ht⟩,rfl⟩
  have hr : remaining (z,0,y) = 1-z := max_eq_right (le_min zero_le_one
    (sub_nonneg.mpr hz.2.le)) |>.trans (min_eq_right (sub_le_self 1 hz.1.le))
  have hh : (q = true ∧ ¬(q = true ∧ t < z)) ↔ q = true ∧ z < t := by
    cases q <;> simp [le_iff_lt_or_eq,hne]
  rw [quote_eq ⟨hz.1.le,hz.2.le⟩]
  simp only [rule,he,hr,hh]
  simp only [source,amount,ite_true,priceAt,ut,vt,
    ite_eq_right (mul_pos hs.1 (sub_pos.mpr hz.2)).ne']

theorem rule_anchor (I : Ranked) (v w : ℝ → ℝ) (s u : ℝ) (E : Set Event)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    I.rule v w s true u E (t,1,I.d) ↔ vt v s t ≤ I.d := by
  simp [rule,vt,remaining,source,min_eq_right (sub_le_self 1 ht.1.le),
    max_eq_right (sub_nonneg.mpr ht.2.le)]

theorem pre_eq (hb : Sound b t) (ht : t ∈ Ioo (0:ℝ) 1)
    (h : (stop r u (I.scene true t b)).1 < t) :
    I.pre r u b = (stop r u (I.scene true t b)).1 := by
  have hh := (before_iff hb ht le_rfl I r u).mpr h
  exact le_antisymm (le_of_not_gt fun h' => (lt_irrefl _)
    ((before_iff hb ht hh.le I r u).mpr h')) (le_of_not_gt fun h' => (lt_irrefl _)
      ((before_iff hb ht h.le I r u).mp h'))

theorem scene_stop_cases (hb : Sound b t) (_ht : t ∈ Ioo (0:ℝ) 1)
    (hstop : e = stop r u (I.scene q t b)) :
    (e = expiry ∨ (q = true ∧ e = (t,1,I.d)) ∨
      (source e = 0 ∧ e.1 ∈ Ioo (0:ℝ) 1 ∧ e.1 ≠ t)) ∧
    (e ≠ expiry → r u {a ∈ I.scene q t b | a.1 < e.1} e) ∧
    (q = true → r u {a ∈ I.scene q t b | a.1 < t} (t,1,I.d) → e.1 ≤ t) := by
  subst e
  have ha (hq : q = true) : (t,1,I.d) ∈ I.scene q t b := by simp [scene,hq]
  rcases scene_cases hb I q r u with ⟨hn,he⟩|he
  · refine ⟨Or.inl he,fun hh => (hh he).elim,fun hq h => ?_⟩
    have hc : (t,1,I.d) ∈ eligible r u (I.scene q t b) := ⟨ha hq,h⟩
    rw [hn] at hc
    exact hc.elim
  refine ⟨?_,fun _ => he.1.2,fun hq h => he.2 _ ⟨ha hq,h⟩⟩
  have hc : ∀ a ∈ pointsOf b, source a = 0 := by rintro _ ⟨_,_,rfl⟩; rfl
  by_cases hq : q = true
  · have hx : stop r u (I.scene q t b) ∈ insert (t,1,I.d) (pointsOf b) := by
      simpa only [scene,hq,ite_true] using he.1.1
    exact .inr (hx.imp (fun ha => ⟨hq,ha⟩) (fun ha => ⟨hc _ ha,hb.2 _ ha⟩))
  · have hx : stop r u (I.scene q t b) ∈ pointsOf b := by
      simpa [scene,hq] using he.1.1
    exact .inr (.inr ⟨hc _ hx,hb.2 _ hx⟩)

end Sharp.IID.Ranked
