module

public import ProphetSecretary.Proofs.Games.CalLabelR
public import ProphetSecretary.Proofs.Games.CalPrior

/-! Conditioning on the amount of an active label. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cal.Label
open Game

variable {G : Game} {i : ℕ} {B : ℝ}

def put (i : ℕ) (z : (ℝ × ℝ) × Sample) := refresh i (z.1.2,z.1.1) z.2

theorem put_map (h : G.bounded B) (hi : i ∈ G.active) :
    MeasurePreserving (put i) (((G.law i).prod uniform).prod G.sample) G.sample := by
  have := (h.2.2.1 i hi).1.1
  have := sample_prob h
  have mp := refresh_map h i
  rw [show G.clocks i = uniform.prod (G.law i) by simp [clocks,hi]] at mp
  exact mp.comp ((Slots.swap_mp (G.law i) uniform).prod (MeasurePreserving.id _))

def mass (G : Game) (i : ℕ) (E : Set Sample) (x : ℝ) :=
  ∫⁻ t, ∫⁻ w, if refresh i (t,x) w ∈ E then 1 else 0 ∂G.sample ∂uniform

theorem total (h : G.bounded B) (hi : i ∈ G.active) {E : Set Sample} (hE : MeasurableSet E) :
    G.sample E = ∫⁻ x, mass G i E x ∂G.law i := by
  have := sample_prob h
  have := (h.2.2.1 i hi).1.1
  have mp := put_map h hi
  have hm : Measurable (fun z => if put i z ∈ E then (1:ℝ≥0∞) else 0) :=
    Measurable.ite (mp.measurable hE) measurable_const measurable_const
  rw [← mp.measure_preimage hE.nullMeasurableSet,
    ← setLIntegral_one,← lintegral_indicator (mp.measurable hE)]
  change (∫⁻ z, if put i z ∈ E then 1 else 0 ∂((G.law i).prod uniform).prod G.sample) = _
  rw [lintegral_prod _ hm.aemeasurable,lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
  rfl

theorem fresh_events (hi : i ∈ G.active) (x t : ℝ) (w : Sample) :
    G.events (refresh i (t,x) w) =
      insert (t,i+1,x) {a ∈ G.events w | i+1 = 0 ∨ source a ≠ i+1} := by
  ext e
  constructor
  · rintro (⟨j,hj,rfl⟩|⟨q,hq,rfl⟩)
    · by_cases hji : j = i
      · subst j; exact Or.inl (by simp [refresh])
      · exact Or.inr ⟨.inl ⟨j,hj,by simp [refresh,hji]⟩,.inr fun he => hji (Nat.succ.inj he)⟩
    · exact Or.inr ⟨.inr ⟨q,hq,rfl⟩,.inr (Nat.succ_ne_zero i).symm⟩
  · rintro (rfl | ⟨⟨j,hj,rfl⟩|⟨q,hq,rfl⟩,hne⟩)
    · exact Or.inl ⟨i,hi,by simp [refresh]⟩
    · have hji : j ≠ i := fun hj => hne.resolve_left (Nat.succ_ne_zero i) (congrArg Nat.succ hj)
      exact Or.inl ⟨j,hj,by simp [refresh,hji]⟩
    · exact Or.inr ⟨q,hq,rfl⟩

theorem fresh_max (hi : i ∈ G.active) (x t : ℝ) (w : Sample)
    (hw : ∀ a ∈ G.events w, amount a ≤ B) (hb : 0 ≤ B) :
    G.M (refresh i (t,x) w) = max x (G.rivals (i+1) w) ∧
    G.rivals (i+1) (refresh i (t,x) w) = G.rivals (i+1) w := by
  let E := {a ∈ G.events w | i+1 = 0 ∨ source a ≠ i+1}
  have he : BddAbove (insert (0:ℝ) (amount '' E)) := by
    refine ⟨B,?_⟩
    rintro _ (rfl|⟨a,ha,rfl⟩)
    · exact hb
    · exact hw _ ha.1
  constructor
  · rw [M,fresh_events hi,maximum,image_insert_eq,insert_comm,csSup_insert he (insert_nonempty _ _)]
    rfl
  · rw [rivals,fresh_events hi,rivals]
    congr 1
    ext a
    simp [source]
    intro hn
    have heq : a ≠ (t,i+1,x) := by rintro rfl; exact hn rfl
    simp [heq,hn]

theorem label_eq {w : Sample} {a : Event} (ha : a ∈ G.events w) (hj : source a = i+1) :
    a = ((w.1 i).1,i+1,(w.1 i).2) := by
  rcases ha with ⟨k,_,rfl⟩|⟨_,_,rfl⟩
  · rw [show k = i from Nat.succ.inj hj]
  · exact False.elim (Nat.succ_ne_zero i hj.symm)

def chosen (G : Game) (i : ℕ) (A : Set ℝ) :=
  {w | G.picked w ≠ expiry ∧ source (G.picked w) = i+1 ∧ amount (G.picked w) ∈ A}

theorem chosen_meas (hl : G.Legal G.optimal) (i : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (chosen G i A) := by
  have hm : Measurable G.picked := hl.1.comp (measurable_const.prodMk measurable_id)
  exact (measurableSet_eq_fun hm measurable_const).compl.inter
    ((measurableSet_eq_fun hm.snd.fst measurable_const).inter (hm.snd.snd hA))

theorem chosen_mass (h : G.bounded B) (hb : G.bonus = 0) (hi : i ∈ G.active) (A : Set ℝ) :
    ∀ᵐ x ∂G.law i, mass G i (chosen G i A) x =
      if x ∈ A then ENNReal.ofReal (G.R (i+1) x) else 0 := by
  have := sample_prob h
  have := (h.2.2.1 i hi).1.1
  have hd := Measure.ae_ae_of_ae_prod ((put_map h hi).quasiMeasurePreserving.ae (times_distinct h))
  have hu : ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.ae_ae_of_ae_prod hd] with x hx
  have he (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (w : Sample)
      (hw : (G.events (refresh i (t,x) w)).InjOn Prod.fst) :
      refresh i (t,x) w ∈ chosen G i A ↔
        (G.H (i+1) t w ∧ G.W (i+1) t w < x) ∧ x ∈ A := by
    have hh := picked_insert G ht (fresh_events hi x t w) (by simp [source]) hw
    rw [← hh]
    change _ ↔ G.picked (refresh i (t,x) w) = (t,i+1,x) ∧ x ∈ A
    constructor
    · rintro ⟨hne,hj,ha⟩
      have hp := label_eq ((G.play_mem_or_expiry G.optimal (0,refresh i (t,x) w)).resolve_right hne) hj
      change G.picked (refresh i (t,x) w) = _ at hp
      simp only [refresh,Function.update_self] at hp ha
      exact ⟨hp,by rw [hp] at ha; exact ha⟩
    · rintro ⟨hp,ha⟩
      simp [chosen,hp,expiry,amount,source,ha]
  rw [R_lintegral h hb]
  by_cases ha : x ∈ A
  · rw [ite_eq_left ha]
    apply lintegral_congr_ae
    filter_upwards [hu,hx] with t ht ht'
    apply lintegral_congr_ae
    filter_upwards [ht'] with w hw
    simp only [he t ht w hw,ha,and_true]
  · have hh (t : ℝ) (w : Sample) : refresh i (t,x) w ∉ chosen G i A := by
      rintro ⟨hne,hj,hy⟩
      have hp := label_eq ((G.play_mem_or_expiry G.optimal (0,refresh i (t,x) w)).resolve_right hne) hj
      change G.picked (refresh i (t,x) w) = _ at hp
      rw [hp] at hy
      exact ha (by simpa [amount,refresh] using hy)
    simp [mass,hh,ha]

end Sharp.PS.Cal.Label
