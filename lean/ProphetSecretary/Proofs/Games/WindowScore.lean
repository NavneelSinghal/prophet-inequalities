module

public import ProphetSecretary.Proofs.Games.WindowList

/-! The ordinary maximum has no mass in (0,d]. Hence no ordinary label
has mass there. At positive support points of a retained label we can
cancel its own CDF and apply calibration to remove possible rival ties. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Window
open Game Prices Windows

variable {E : Normal} {n i m : ℕ} {G : Game} {B x : ℝ} {D : Fin m}
open Windows.Percentile
variable {A : Windows.System m} {u t : ℝ} {j : Fin m}

theorem main_ge (h : E.valid) (hl : Listed E A.X D) : ∀ᵐ x ∂A.X D, E.d ≤ x := by
  rw [hl.main]
  have ha : ∀ᵐ y ∂E.D, y = E.d ∨ y ∈ Ioc E.a E.G.V :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ha.mono fun _ hy => hy.elim (fun h => h.ge) (fun ha => ((Area.d_lt h).trans ha.1).le)

theorem low_prod (h : E.valid) (hl : Listed E A.X D) (hx : x ∈ Icc 0 E.d) :
    (∏ i ∈ Finset.univ.erase D, (A.X i).real (Iic x)) = E.q := by
  rw [hl.ordinary x hx.1]
  refine measureReal_congr ?_
  filter_upwards [Area.ordinary_gap h] with z hz
  exact ⟨fun hle => hz.resolve_right (fun ha => (hx.2.trans_lt (Area.d_lt h)).not_ge (ha.trans hle)),
    fun h0 => le_trans h0.le hx.1⟩

theorem none_eq (h : E.valid) (hl : Listed E A.X D) :
    E.q = ∏ i ∈ Finset.univ.erase D, (A.X i).real {0} := by
  rw [← low_prod h hl ⟨le_rfl,(Area.d_pos h).le⟩]
  refine Finset.prod_congr rfl fun i _ => measureReal_congr ?_
  filter_upwards [(hl.offers i).2.1] with x hx
  exact ⟨fun h => le_antisymm h hx,fun h => (mem_singleton_iff.mp h).le⟩

theorem ordinary_q (h : E.valid) (hl : Listed E A.X D) (hj : j ≠ D) :
    E.q ≤ (A.X j).real (Iic 0) := by
  have : ∀ i, IsProbabilityMeasure (A.X i) := fun i => (hl.offers i).1
  rw [← low_prod h hl ⟨le_rfl,(Area.d_pos h).le⟩,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)]
  exact mul_le_of_le_one_right measureReal_nonneg
    (Finset.prod_le_one₀ (fun _ _ => measureReal_nonneg) fun _ _ => measureReal_le_one)

theorem ordinary_gap (h : E.valid) (hl : Listed E A.X D) (hj : j ≠ D) :
    ∀ᵐ x ∂A.X j, x = 0 ∨ E.d < x := by
  have : ∀ i, IsProbabilityMeasure (A.X i) := fun i => (hl.offers i).1
  have hd := (Area.d_pos h).le
  have hm (i : Fin m) : (A.X i).real (Iic 0) ≤ (A.X i).real (Iic E.d) :=
    measureReal_mono (Iic_subset_Iic.mpr hd)
  have he : (A.X j).real (Iic 0) = (A.X j).real (Iic E.d) := by
    refine (hm j).eq_or_lt.resolve_right fun he => ?_
    have hp := Finset.prod_lt_prod₀ (s := Finset.univ.erase D)
      (fun i hi => (Area.q_range h).1.trans_le (ordinary_q h hl (Finset.mem_erase.mp hi).1))
      (fun i _ => hm i) ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩,he⟩
    exact hp.ne ((low_prod h hl ⟨le_rfl,hd⟩).trans (low_prod h hl ⟨hd,le_rfl⟩).symm)
  have hz : (A.X j) (Iic E.d \ Iic 0) = 0 := by
    rw [← measureReal_eq_zero_iff,measureReal_sdiff (Iic_subset_Iic.mpr hd) measurableSet_Iic,he,sub_self]
  filter_upwards [(hl.offers j).2.1, measure_eq_zero_iff_ae_notMem.mp hz] with x hx hz
  exact hx.eq_or_lt.imp Eq.symm fun hx => lt_of_not_ge fun h => hz ⟨h,hx.not_ge⟩

theorem score_upper (hl : Listed E A.X D) (j : Fin m) (u : ℝ) :
    A.Q j u ≤ ∏ i ∈ Finset.univ.erase j, (A.X i).real (Iic (quantile (A.X j) u)) := by
  have : ∀ i, IsProbabilityMeasure (A.X i) := fun i => (hl.offers i).1
  refine Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) fun i _ => measureReal_mono ?_
  split
  · exact Iio_subset_Iic_self
  · exact Subset.rfl

theorem main_score (h : E.valid) (hl : Listed E A.X D)
    (hx : E.d ≤ quantile (A.X D) u) : E.q ≤ A.Q D u := by
  have : ∀ i, IsProbabilityMeasure (A.X i) := fun i => (hl.offers i).1
  rw [none_eq h hl]
  refine Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) fun i _ =>
    measureReal_mono (singleton_subset_iff.mpr ?_)
  have hp := (Area.d_pos h).trans_le hx
  split
  · exact hp
  · exact hp.le

theorem main_score_gt (h : E.valid) (hl : Listed E A.X D)
    (hx : E.d ≤ quantile (A.X D) u) (hq : E.q < A.Q D u) :
    E.d < quantile (A.X D) u := by
  refine hx.eq_or_lt.resolve_left fun he => ?_
  have hp := score_upper hl D u
  rw [← he,low_prod h hl ⟨(Area.d_pos h).le,le_rfl⟩] at hp
  exact hq.not_ge hp

theorem score_pos (h : E.valid) (hl : Listed E A.X D) (hj : j ≠ D)
    (hp : 0 < A.Q j u) : 0 < quantile (A.X j) u := by
  refine lt_of_not_ge fun hx => ?_
  have hz : (A.X D) (Iic (quantile (A.X j) u)) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [main_ge h hl] with x he using
      fun hm => (Area.d_pos h).not_ge (he.trans (le_trans hm hx))
  have hs := hp.trans_le (score_upper hl j u)
  exact hs.ne' (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩)
    (by rw [measureReal_def,hz,ENNReal.toReal_zero]))

theorem score_beat (h : E.valid) (hl : Listed E A.X D) (hi : i ∈ E.G.active)
    (he : A.X j = E.G.law i) (hu : u ∈ Ioo (0:ℝ) 1) (hx : 0 < quantile (A.X j) u)
    (hs : supports (A.X j) (quantile (A.X j) u)) :
    A.Q j u ≤ E.G.beat i (quantile (A.X j) u) := by
  let x := quantile (A.X j) u
  have := (hl.offers j).1
  have hp : 0 < (A.X j).real (Iic x) := hu.1.trans_le (quantile_spec hu.2).2
  have hs' : supports (E.G.marks (i+1)) x := by
    change supports (E.G.law i) x
    rw [← he]
    exact hs
  obtain ⟨h₁,h₂⟩ := (Area.cal h).2.2.1 (i+1) (.inr ⟨i,hi,rfl⟩) x hx hs'
  have hc : E.G.beat i x = prob E.G.sample (fun w => E.G.rivals (i+1) w ≤ x) :=
    mul_left_cancel₀ Area.c_pos.ne' (h₁.symm.trans h₂)
  apply (score_upper hl j u).trans
  apply le_of_mul_le_mul_left _ hp
  rw [Finset.mul_prod_erase _ (fun k => (A.X k).real (Iic x)) (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ D),hl.ordinary x hx.le,hl.main,
    ← cdf_normal h,cdf_label (Area.bound h) hi,hc]
  exact le_of_eq (by rw [he])

end Sharp.PS.Window
