module

public import ProphetSecretary.Proofs.Games.WindowScore
import Mathlib.Tactic.Linarith

/-! The two window caps of win.tex follow from the strict lower
percentile at the observed value, even when that value is an atom. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Window
open Game Prices Windows

variable {E : Normal} {n i m : ℕ} {G : Game} {B x : ℝ} {D : Fin m}
open Windows.Percentile
variable {A : Windows.System m} {u t : ℝ} {j : Fin m}

theorem h_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Windows.h a ≤ Windows.h b := by
  have hb := ha.trans hab
  unfold Windows.h
  refine max_le_max (mul_le_mul_of_nonneg_left hab (by norm_num)) ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem h_unit (ht : t ∈ Windows.unit) : Windows.h t ∈ Windows.unit := by
  refine ⟨le_max_of_le_left (mul_nonneg (by norm_num) ht.1),
    (h_mono ht.1 ht.2).trans ?_⟩
  norm_num [Windows.h]

theorem amount_map (hl : Listed E A.X D) (j : Fin m) :
    MeasurePreserving (quantile (A.X j)) uniform (A.X j) :=
  ⟨Key.meas_amount A hl.offers j,Key.amount_law A hl.offers j⟩

theorem quantile_below (hl : Listed E A.X D) (j : Fin m) (hu : u ∈ Ioo (0:ℝ) 1) :
    (A.X j).real (Iio (quantile (A.X j) u)) ≤ u := by
  trans uniform.real (Iic u)
  · rw [← (amount_map hl j).measureReal_preimage measurableSet_Iio.nullMeasurableSet]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_open] with y hy hlt
    exact (lt_of_not_ge fun hge =>
      (show quantile (A.X j) y < quantile (A.X j) u from hlt).not_ge
        (Key.mono_amount A hl.offers j hu.2 hy.2 hge)).le
  · exact (uniform_Iic_unit ⟨hu.1.le,hu.2.le⟩).le

theorem rank_le (h : E.valid) (hl : Listed E A.X D) (hr : RankBound E)
    (hi : i ∈ E.G.active) (he : A.X j = E.G.law i)
    (hu : u ∈ Ioo (0:ℝ) 1) (hx : 0 < quantile (A.X j) u)
    (hs : supports (A.X j) (quantile (A.X j) u)) (hne : i ≠ 0 ∨ quantile (A.X j) u ≠ E.d)
    (ht : 0 ≤ t) (ht' : t < A.Q j u) : Windows.h t ≤ u := by
  let x := quantile (A.X j) u
  let f := E.G.beat i x
  have hf : t ≤ f := ht'.le.trans (score_beat h hl hi he hu hx hs)
  have he' : supports (E.G.law i) x := he ▸ (show supports (A.X j) x from hs)
  have hp := hr i hi x hx he' hne
  change f * max 0.150 (0.277/(1+1.085*f)) ≤ (E.G.law i).real (Iio x) at hp
  rw [mul_max_of_nonneg _ _ (ht.trans hf),mul_div_assoc',mul_comm f 0.150,
    mul_comm f 0.277,← he] at hp
  exact ((h_mono ht hf).trans hp).trans (quantile_below hl j hu)

theorem tail_le (j : Fin m) {a : ℝ} (ha : a ∈ Windows.unit)
    (hs : ∀ᵐ u ∂uniform, t < A.Q j u → a ≤ u) : A.ρ j t ≤ 1-a := by
  trans uniform.real (Ici a)
  · exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)
  · rw [← compl_Iio,measureReal_compl measurableSet_Iio,probReal_univ,
      measureReal_congr Iio_ae_eq_Iic,uniform_Iic_unit ha]

theorem tail_one (h : E.valid) (hl : Listed E A.X D) (ht : t < E.q) :
    A.ρ D t = 1 := by
  refine (measureReal_congr (t := univ) ?_).trans probReal_univ
  filter_upwards [(amount_map hl D).quasiMeasurePreserving.ae (main_ge h hl)] with u hu
  exact iff_of_true (ht.trans_le (main_score h hl hu)) (mem_univ _)

theorem tail_main (h : E.valid) (hl : Listed E A.X D) (hr : RankBound E)
    (ht : t ∈ Windows.unit) (htq : E.q < t) :
    A.ρ D t ≤ 1-max E.p (Windows.h t) := by
  have := Area.D_prob h
  have hp : E.p ≤ 1 := measureReal_le_one
  have ha := h_unit ht
  refine tail_le D ⟨ha.1.trans (le_max_right _ _),max_le hp ha.2⟩ ?_
  have hm := (amount_map hl D).quasiMeasurePreserving
  filter_upwards [ae_open,hm.ae (main_ge h hl),hm.ae (Cal.support_ae _)] with u hu hx hs hu'
  have hg := main_score_gt h hl hx (htq.trans hu')
  refine max_le ?_ (rank_le h hl hr (Area.active h) hl.main hu
    ((Area.d_pos h).trans hg) hs (.inr hg.ne') ht.1 hu')
  refine le_trans ?_ (quantile_below hl D hu)
  have := (hl.offers D).1
  unfold Normal.p
  rw [← hl.main]
  exact measureReal_mono (singleton_subset_iff.mpr hg)

theorem tail_ordinary (h : E.valid) (hl : Listed E A.X D) (hr : RankBound E) (hj : j ≠ D)
    (ht : t ∈ Windows.unit) : A.ρ j t ≤ 1-max E.q (Windows.h t) := by
  have hq := Area.q_range h
  refine tail_le j ⟨hq.1.le.trans (le_max_left _ _),max_le hq.2.le (h_unit ht).2⟩ ?_
  have hm := (amount_map hl j).quasiMeasurePreserving
  filter_upwards [ae_open,hm.ae (Cal.support_ae _)] with u hu hs hu'
  have hx := score_pos h hl hj (ht.1.trans_lt hu')
  have := (hl.offers j).1
  have hu₀ : (A.X j).real (Iic 0) ≤ u :=
    (measureReal_mono (Iic_subset_Iio.mpr hx)).trans (quantile_below hl j hu)
  refine max_le ((ordinary_q h hl hj).trans hu₀) ?_
  rcases hl.labels j hj with hnew|⟨k,hk,hkn,he⟩
  · exact ((h_mono ht.1 ht.2).trans hnew).trans hu₀
  · exact rank_le h hl hr hk he hu hx hs (.inl hkn) ht.1 hu'

theorem hypotheses (h : E.valid) (hl : Listed E A.X D) (hr : RankBound E) (ha : A.base)
    {β : ℝ} (hβ : β*E.q ≤ E.p) : A.hypotheses D E.d E.q β := by
  refine ⟨ha,Area.d_pos h,Area.q_range h,hl.bounded,main_ge h hl,
    fun _ hj => ordinary_gap h hl hj,none_eq h hl,by rw [hl.main]; exact hβ,?_⟩
  intro i
  refine ⟨fun _ _ _ _ hle => measureReal_mono (fun _ hx => lt_of_le_of_lt hle hx),
    fun _ _ => ⟨measureReal_nonneg,measureReal_le_one⟩,?_⟩
  filter_upwards [ae_open] with t ht
  have ht' : t ∈ Windows.unit := ⟨ht.1.le,ht.2.le⟩
  by_cases hi : i = D
  · subst i
    simp only [decide_true,ite_true]
    exact ⟨tail_one h hl,fun hq => (tail_main h hl hr ht' hq).trans
      (sub_le_sub_left (max_le_max hβ le_rfl) _)⟩
  · simpa [hi] using tail_ordinary h hl hr hi ht'

end Sharp.PS.Window
