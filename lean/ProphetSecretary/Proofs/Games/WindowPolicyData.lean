module

public import ProphetSecretary.Proofs.Windows.Profile
public import ProphetSecretary.Proofs.Finite.Clocks
public import ProphetSecretary.Proofs.Games.ClipPay
public import ProphetSecretary.Proofs.Games.ClipReach
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Window
open Game Windows
variable {n : ℕ} {A : Windows.System n} {G : Game} {B : ℝ} {a : Fin n ↪ ℕ}

/-! win.tex:123–153. Evaluate a score directly from the observed
amount, breaking ties by label priority. The policy uses this score
to decide whether the clock lies in the final window. -/

def chance (A : Windows.System n) (i : Fin n) (x : ℝ) :=
  ∏ j ∈ Finset.univ.erase i, (A.X j).real (Key.rival i j x)

def duration (A : Windows.System n) (i : Fin n) (x : ℝ) :=
  min 1 (A.length i (chance A i x))

def rule (A : Windows.System n) (a : Fin n ↪ ℕ) : Policy :=
  fun _ _ e => ∃ i, source e = a i + 1 ∧ 1-e.1 ≤ duration A i (amount e)

def safe (A : Windows.System n) (i : Fin n) (s : ℝ) :=
  {p : ℝ × ℝ | 1-p.1 ≤ duration A i p.2 → 1-s ≤ p.1}

def rectangle (a : Fin n ↪ ℕ) (F : Finset (Fin n)) (U : Fin n → Set (ℝ × ℝ)) :=
  {w : Sample | ∀ i ∈ F, w.1 (a i) ∈ U i}

theorem chance_mem (ha : A.base) (i : Fin n) (x : ℝ) : chance A i x ∈ Windows.unit := by
  have : ∀ j, IsProbabilityMeasure (A.X j) := fun j => (ha.2.1 j).1
  exact ⟨Finset.prod_nonneg (fun _ _ => measureReal_nonneg),
    Finset.prod_le_one₀ (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one)⟩

theorem chance_meas (ha : A.base) (i : Fin n) : Measurable (chance A i) := by
  have : ∀ j, IsProbabilityMeasure (A.X j) := fun j => (ha.2.1 j).1
  unfold chance
  apply Finset.measurable_prod
  intro j _
  exact Monotone.measurable fun _ _ h => measureReal_mono (Key.mono_rival i j h)

theorem duration_meas (ha : A.base) (i : Fin n) : Measurable (duration A i) :=
  measurable_const.min ((continuousOn_iff_continuous_domRestrict.mp
    (ha.2.2.2.1 i).1).measurable.comp
      ((chance_meas ha i).subtype_mk (h:=chance_mem ha i)))

theorem duration_mem (ha : A.base) (i : Fin n) (x : ℝ) : duration A i x ∈ Windows.unit :=
  ⟨le_min zero_le_one (Profile.len_ge ha i (chance_mem ha i x)),min_le_left _ _⟩

theorem duration_eq (ha : A.base) (ht : A.time 1 ≤ 1) (i : Fin n) (u : ℝ) :
    duration A i (quantile (A.X i) u) = A.length i (A.Q i u) :=
  min_eq_right ((Profile.duration_le ha i u).trans ht)

theorem safe_meas (ha : A.base) (i : Fin n) (s : ℝ) : MeasurableSet (safe A i s) :=
  measurableSet_setOfPred.mpr ((measurableSet_setOfPred.mp (measurableSet_le
    (measurable_const.sub measurable_fst) ((duration_meas ha i).comp measurable_snd))).imp
      (measurableSet_setOfPred.mp (measurableSet_le measurable_const measurable_fst)))

theorem legal (h : G.bounded B) (hr : Clocks.Realizes G A.X a) (ha : A.base) :
    G.Legal (rule A a) := by
  have := sample_prob h
  apply legal_of_decisions
  · intro e he
    have hm : MeasurableSet {w | e w ∈ eligible (rule A a) 0 (G.events w)} := by
      change MeasurableSet ({w | e w ∈ G.events w} ∩
        {w | ∃ j, source (e w) = a j+1 ∧ 1-(e w).1 ≤ duration A j (amount (e w))})
      refine (G.measurable_event he).inter ?_
      rw [measurableSet_setOfPred]
      refine Measurable.exists fun j => Measurable.and ?_ ?_
      · exact measurableSet_setOfPred.mp (measurableSet_eq_fun he.snd.fst measurable_const)
      · exact measurableSet_setOfPred.mp (measurableSet_le (measurable_const.sub he.fst)
          ((duration_meas ha j).comp he.snd.snd))
    exact measurable_snd hm
  · filter_upwards [(measurePreserving_snd (μ := uniform)).quasiMeasurePreserving.ae
      (Clocks.empty_stream h hr.stream)] with z hz hne
    have hf : (G.events z.2).Finite := by
      rw [Clocks.events_eq hr _ hz]
      exact finite_range _
    obtain ⟨e,he,hl⟩ := exists_min_image (G.candidates (rule A a) z) Prod.fst
      (hf.subset fun _ he => he.1) hne
    exact ⟨e,he,hl⟩

theorem rectangle_meas (a : Fin n ↪ ℕ) (F : Finset (Fin n))
    {U : Fin n → Set (ℝ × ℝ)} (hu : ∀ i, MeasurableSet (U i)) :
    MeasurableSet (rectangle a F U) := by
  simp only [rectangle,ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    ((measurable_pi_apply (a i)).comp measurable_fst) (hu i)

theorem clocks_eq (hr : Clocks.Realizes G A.X a) (i : Fin n) :
    G.clocks (a i) = uniform.prod (A.X i) := by
  have hi : a i ∈ G.active := hr.active.symm ▸ ⟨i,rfl⟩
  simp [Game.clocks,hi,hr.law]

theorem rectangle_prob (h : G.bounded B) (hr : Clocks.Realizes G A.X a) (ha : A.base)
    (F : Finset (Fin n)) {U : Fin n → Set (ℝ × ℝ)} (hu : ∀ i, MeasurableSet (U i)) :
    G.sample.real (rectangle a F U) = ∏ i ∈ F, (uniform.prod (A.X i)).real (U i) := by
  have := clocks_prob h
  have := batches_prob h
  have hp := (Clocks.finite_projection G.clocks a).comp
      (measurePreserving_fst (ν := Measure.infinitePi G.batches))
  rw [show (fun i => G.clocks (a i)) = _ from funext (clocks_eq hr)] at hp
  have : ∀ i, IsProbabilityMeasure (A.X i) := fun i => (ha.2.1 i).1
  refine Eq.trans (hp.measureReal_preimage
    (MeasurableSet.pi F.countable_toSet (fun i _ => hu i)).nullMeasurableSet) ?_
  rw [measureReal_def,Measure.pi_pi_finset,ENNReal.toReal_prod]
  rfl


theorem safe_prob (ha : A.base) (ht : A.time 1 ≤ 1) (i : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    (uniform.prod (A.X i)).real (safe A i s) = A.B i s := by
  have := (ha.2.1 i).1
  let D := (safe A i s)ᶜ
  have hd : MeasurableSet D := (safe_meas ha i s).compl
  have he (x : ℝ) :
      (∫ t, D.indicator (fun _ => (1:ℝ)) (t,x) ∂uniform) = pos (duration A i x-s) := by
    let l := 1-duration A i x
    have hu : Ioc l (1-s) ⊆ Ioc (0:ℝ) 1 :=
      Ioc_subset_Ioc (sub_nonneg.mpr (duration_mem ha i x).2) (sub_le_self _ hs)
    have hh : (fun t => D.indicator (fun _ => (1:ℝ)) (t,x)) =
        (Ico l (1-s)).indicator (fun _ => (1:ℝ)) := by
      funext t
      have hw : (t,x) ∈ D ↔ t ∈ Ico l (1-s) := by
        simp only [D,mem_compl_iff,safe,mem_ofPred_eq,not_imp,not_le,mem_Ico,l,sub_le_comm]
      simp only [indicator,hw]
    rw [hh]
    change (∫ t, (Ico l (1-s)).indicator (fun _ => (1:ℝ)) t ∂uniform) = _
    rw [integral_indicator_const _ measurableSet_Ico,smul_eq_mul,mul_one,uniform,
      measureReal_restrict_apply measurableSet_Ico,measureReal_congr
        (Ico_ae_eq_Ioc.inter (show Ioc (0:ℝ) 1 =ᵐ[volume] Ioc 0 1 from .rfl)),
      inter_eq_left.mpr hu,Real.volume_real_Ioc]
    simp [pos,l]
  have hi : Integrable (D.indicator (fun _ => (1:ℝ))) (uniform.prod (A.X i)) :=
    (integrable_const _).indicator hd
  have hm : Measurable (fun x => pos (duration A i x-s)) :=
    ((duration_meas ha i).sub measurable_const).max measurable_const
  have hp : MeasurePreserving (quantile (A.X i)) uniform (A.X i) :=
    ⟨Key.meas_amount A ha.2.1 i,Key.amount_law A ha.2.1 i⟩
  have hv := integral_prod_symm _ hi
  rw [integral_indicator_const _ hd,smul_eq_mul,mul_one] at hv
  unfold D at hv he
  rw [probReal_compl_eq_one_sub (safe_meas ha i s)] at hv
  simp_rw [he] at hv
  rw [← integral_pull hp hm] at hv
  simp_rw [duration_eq ha ht i] at hv
  unfold Windows.System.B
  linarith only [hv]

/-- Average the contribution of one label. Conditionally on its
clock and mark, the tests on its rivals are independent. -/
theorem payment (h : G.bounded B) (hr : Clocks.Realizes G A.X a) (ha : A.base)
    (i : Fin n) {f : Sample → ℝ} (hm : Measurable f) (hi : Integrable f G.sample)
    (ok : ℝ × ℝ → Prop) (U : ℝ × ℝ → Fin n → Set (ℝ × ℝ))
    (hu : ∀ p j, MeasurableSet (U p j))
    (he : ∀ᵐ w ∂G.sample, f w =
      if ok (w.1 (a i)) ∧ w ∈ rectangle a (Finset.univ.erase i) (U (w.1 (a i)))
      then (w.1 (a i)).2 else 0) :
    (∫ w, f w ∂G.sample) =
      ∫ x, ∫ t, if ok (t,x)
        then (∏ j ∈ Finset.univ.erase i, (uniform.prod (A.X j)).real (U (t,x) j))*x
        else 0 ∂uniform ∂A.X i := by
  have := sample_prob h
  have := (ha.2.1 i).1
  have hp := refresh_map h (a i)
  rw [clocks_eq hr i] at hp
  have hf := (hp.integrable_comp hm.aestronglyMeasurable).mpr hi
  let k := fun p : ℝ × ℝ => ∫ w, f (refresh (a i) p w) ∂G.sample
  have hi' : Integrable k (uniform.prod (A.X i)) := hf.integral_prod_left
  rw [← integral_pull hp hm]
  refine (integral_prod _ hf).trans ?_
  change (∫ p, k p ∂uniform.prod (A.X i)) = _
  rw [integral_prod_symm _ hi']
  have he' := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae he)
  have he'' := Measure.ae_ae_of_ae_prod ((Slots.swap_mp (A.X i) uniform).quasiMeasurePreserving.ae he')
  refine integral_congr_ae (he''.mono fun x hx => integral_congr_ae (hx.mono fun t ht => ?_))
  let D := rectangle a (Finset.univ.erase i) (U (t,x))
  have hd := rectangle_meas a (Finset.univ.erase i) (hu (t,x))
  have hw (w : Sample) : refresh (a i) (t,x) w ∈ D ↔ w ∈ D := by
    apply forall_congr'
    intro j
    refine forall_congr' fun hj => ?_
    have hn := a.injective.ne (Finset.mem_erase.mp hj).1
    simp [refresh,Function.update_of_ne hn]
  have hk : k (t,x) = ∫ w, D.indicator (fun _ => if ok (t,x) then x else 0) w ∂G.sample := by
    refine integral_congr_ae ?_
    filter_upwards [ht] with w hw'
    have hfix : (refresh (a i) (t,x) w).1 (a i) = (t,x) := Function.update_self ..
    dsimp only [Prod.swap] at hw'
    simp only [hw',hfix]
    change (if ok (t,x) ∧ refresh (a i) (t,x) w ∈ D then x else 0) = _
    simp only [hw,indicator]
    by_cases hw'' : w ∈ D <;> simp [hw'']
  dsimp only
  rw [hk,integral_indicator_const _ hd,rectangle_prob h hr ha _ (hu _),smul_eq_mul,mul_ite,mul_zero]

end Sharp.PS.Window

