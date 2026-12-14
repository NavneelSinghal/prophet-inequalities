module

public import ProphetSecretary.Proofs.Games.SlotsSuperpose
public import ProphetSecretary.Trials

/-! Reaching time t without a positive offer, ps/cap.tex lines 90–97.
The label clocks are independent. For the stream we combine the
probabilities of avoiding the same region in every mark band. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.First
open Game

def reach (G : Game) (t : ℝ) : Set Sample :=
  {w | ∀ e ∈ G.events w, 0 < amount e → t ≤ e.1}

private def early (t : ℝ) : Set (ℝ × ℝ) := Iio t ×ˢ Ioi 0
private def safe (G : Game) (t : ℝ) (i : ℕ) :=
  if i ∈ G.active then (early t)ᶜ else univ

private theorem early_meas (t : ℝ) : MeasurableSet (early t) :=
  measurableSet_Iio.prod measurableSet_Ioi

private theorem safe_meas (G : Game) (t : ℝ) (i : ℕ) : MeasurableSet (safe G t i) := by
  unfold safe
  split
  · exact (early_meas _).compl
  · exact .univ

private theorem reach_eq (G : Game) (t : ℝ) :
    reach G t = univ.pi (safe G t) ×ˢ univ.pi (fun _ : ℕ => Slots.avoid (early t)) := by
  ext w
  simp only [mem_prod,Set.mem_pi,mem_univ,forall_const]
  constructor
  · intro h
    constructor
    · intro i
      by_cases hi : i ∈ G.active
      · rw [safe,ite_eq_left hi]
        intro he
        exact (h _ (.inl ⟨i,hi,rfl⟩) he.2).not_gt he.1
      · simp [safe,hi]
    · intro k
      exact disjoint_left.mpr fun p hp he =>
        (h _ (.inr ⟨p,mem_iUnion.mpr ⟨k,hp⟩,rfl⟩) he.2).not_gt he.1
  · rintro ⟨hl,hs⟩ _ (⟨i,hi,rfl⟩|⟨p,hp,rfl⟩) hpos
    · have h := hl i
      rw [safe,ite_eq_left hi] at h
      exact le_of_not_gt fun ht => h ⟨ht,hpos⟩
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hp
      exact le_of_not_gt fun ht => disjoint_left.mp (hs k) hk ⟨ht,hpos⟩

theorem reach_meas (G : Game) (t : ℝ) : MeasurableSet (reach G t) := by
  rw [reach_eq]
  exact (MeasurableSet.univ_pi (safe_meas G t)).prod
    (.univ_pi fun _ => Slots.avoid_measurable (early_meas t))

variable {G : Game} {B t : ℝ}

private theorem early_mass (μ : Law) [IsFiniteMeasure μ] (ht : t ∈ Icc 0 1) :
    (uniform.prod μ).real (early t) = t * μ.real (Ioi 0) := by
  have : NullSingletonClass uniform := by unfold uniform; infer_instance
  rw [early,measureReal_prod_prod,measureReal_congr Iio_ae_eq_Iic,uniform,
    measureReal_restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,min_eq_right ht.2,
    volume_real_Ioc_of_le ht.1,sub_zero]

private theorem label_prob (h : G.bounded B) (ht : t ∈ Icc 0 1) :
    (Measure.infinitePi G.clocks).real (univ.pi (safe G t)) =
      ∏' i : G.active, (1 - t * (G.law i).real (Ioi 0)) := by
  have := clocks_prob h
  let a := fun i => G.clocks i (safe G t i)
  have ha (i : ℕ) : a i ≤ 1 := prob_le_one
  have htend := (ENNReal.tendsto_toReal
    ((tprod_le_one ha).trans_lt ENNReal.one_lt_top).ne).comp
      (ENNReal.multipliable_of_le_one ha).hasProd
  have hp : HasProd (fun i => (a i).toReal) (∏' i, a i).toReal := by
    simpa only [Function.comp_def, ENNReal.toReal_prod] using! htend
  rw [Measure.real,Measure.infinitePi_pi_univ _ (safe_meas G t),← hp.tprod_eq,
    tprod_subtype G.active (fun i => 1 - t * (G.law i).real (Ioi 0))]
  refine tprod_congr fun i => ?_
  by_cases hi : i ∈ G.active
  · have := (h.2.2.1 i hi).1.1
    change (G.clocks i).real (safe G t i) = _
    rw [Set.mulIndicator_of_mem hi,safe,ite_eq_left hi,clocks,ite_eq_left hi,
      measureReal_compl (early_meas _),probReal_univ,early_mass _ ht]
  · simp [a,safe,hi]

private theorem stream_prob (G : Game) [IsFiniteMeasure G.ν] (ht : t ∈ Icc 0 1) :
    (Measure.infinitePi G.batches).real (univ.pi (fun _ : ℕ => Slots.avoid (early t))) =
      exp (-(t * G.ν.real (Ioi 0))) := by
  have : ∀ i, IsProbabilityMeasure (G.batches i) := by intro i; unfold batches; infer_instance
  have he : Slots.regions (fun _ => early t) = early t := by
    ext p
    rw [Slots.regions,mem_iUnion]
    refine ⟨fun ⟨_,hk⟩ => hk.1, fun hp => ?_⟩
    have hm : p.2 ∈ ⋃ k, band k := by rw [band_cover]; exact (show 0 < p.2 from hp.2).le
    obtain ⟨k,hk⟩ := mem_iUnion.mp hm
    exact ⟨k,hp,trivial,hk⟩
  rw [Measure.real,Measure.infinitePi_pi_univ _ (fun _ => Slots.avoid_measurable (early_meas t))]
  simp only [batches]
  rw [Slots.avoid_regions G.ν (fun _ => early t) (fun _ => early_meas t), he,
    Slots.avoid_probability _ (early_meas t), ENNReal.toReal_ofReal (exp_pos _).le, early_mass _ ht]

theorem reach_law (h : G.bounded B) [IsFiniteMeasure G.ν] (ht : t ∈ Icc 0 1) :
    G.sample.real (reach G t) =
      (∏' i : G.active, (1 - t * (G.law i).real (Ioi 0))) * exp (-(t * G.ν.real (Ioi 0))) := by
  have := clocks_prob h
  have := batches_prob h
  rw [reach_eq]
  change ((Measure.infinitePi G.clocks).prod (Measure.infinitePi G.batches)).real _ = _
  rw [measureReal_prod_prod,label_prob h ht,stream_prob G ht]

theorem stream_pos (h : G.finiteUnit) : G.ν univ < ⊤ ∧ ∀ᵐ y ∂G.ν, 0 < y := by
  obtain ⟨B,hb⟩ := h.1.1
  have hz : ∀ᵐ y ∂G.ν, y ≠ 0 := by simpa [ae_iff] using h.1.2.2
  have hp : ∀ᵐ y ∂G.ν, 0 < y := by
    filter_upwards [hb.2.2.2.1,hz] with y hy hn
    exact hy.1.lt_of_ne hn.symm
  have he : G.ν univ = G.ν (Ioi 0) := by
    apply measure_congr
    filter_upwards [hp] with y hy
    exact ⟨fun _ => hy,fun _ => trivial⟩
  exact ⟨he ▸ (Game.stream_le_intensity G _).trans_lt h.2.2,hp⟩

theorem subset_finite (h : G.finiteUnit) (S : Set ℕ) (s : ℝ) :
    IsFiniteMeasure (G.subset S s).ν := by
  constructor
  rw [Game.subset,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (stream_pos h).1

end Sharp.PS.First
