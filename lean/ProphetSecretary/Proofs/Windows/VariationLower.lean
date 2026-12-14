module

public import ProphetSecretary.Proofs.Windows.VariationCompare

/-! The individual window gives a subsolution of the cut equation. The
change of variables from winning probability to window duration yields
the logarithm of the individual survival probability. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Variation
open Percentile

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

open Profile Length
variable {n : ℕ} {A : System n} (ha : A.base) (i : Fin n)
  {p : Weights} {θ : ℝ}

def single (A : System n) (i : Fin n) : Fn := A.B i ∘ A.length i

include ha

lemma is_tail : IsTail (A.ρ i) := ⟨A.Q i, Key.meas_score A ha.2.1 i, rfl⟩

lemma interp_data (hp : p.valid A.g) (hb : p.between A.g A.F) (hθ : θ ∈ unit) :
    Data (A.ρ i) (p.interp A.F θ) (A.F 0) := by
  have haF : AntitoneOn A.F unit := fun _ hx _ hy hxy =>
    div_le_div_of_nonneg_left ha.2.2.1.1.le (Spos ha (time_nonneg ha hx))
      (S_mono ha (time_nonneg ha hx) (time_nonneg ha hy) (time_mono ha hx hy hxy))
  have hg := ha.2.2.1.1
  have h0 : (0:ℝ) ∈ unit := ⟨le_rfl, zero_le_one⟩
  refine ⟨tail_anti _, fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩,
    hp.1.1.add (continuousOn_const.mul ((F_cont ha).sub hp.1.1)), ?_, ?_,
    hg.trans_le (F_lower ha h0)⟩
  · intro x hx y hy hxy
    unfold Weights.interp
    linarith [mul_le_mul_of_nonneg_left (haF hx hy hxy) hθ.1,
      mul_le_mul_of_nonneg_left (hp.2.2.1 hx hy hxy) (sub_nonneg.mpr hθ.2)]
  · intro x hx
    unfold Weights.interp
    have H := sub_nonneg.mpr (hb _ hx).2.1
    exact ⟨(hg.trans_le (hb _ hx).1).trans_le (le_add_of_nonneg_right (mul_nonneg hθ.1 H)),
      (by linarith [mul_le_of_le_one_left H hθ.2, haF h0 hx hx.1])⟩

lemma others_pos (hx : 0 ≤ x) : 0 < A.others i x :=
  Finset.prod_pos fun j _ => Bpos ha j hx

lemma length_deriv (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (A.length i) (A.g / A.others i (A.length i x)) x := by
  have hc := (ha.2.2.2.1 i).1.continuousAt (Icc_mem_nhds hx.1 hx.2)
  have ho := (regular ha).bound.others_cont i
  have hf : HasDerivAt (fun s => primitive A i s / A.g)
      (A.others i (A.length i x) / A.g) (A.length i x) :=
    (intervalIntegral.integral_hasDerivAt_right (ho.intervalIntegrable _ _)
      ho.stronglyMeasurable.stronglyMeasurableAtFilter ho.continuousAt).div_const _
  have hg := ha.2.2.1.1
  have h := HasDerivAt.of_local_left_inverse hc hf
    (div_pos (others_pos ha i (len_ge ha i (Ioo_subset_Icc_self hx))) hg).ne' (by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
      rw [primitive, (ha.2.2.2.1 i).2.2.2.2 z hz, mul_div_cancel_left₀ _ hg.ne'])
  rwa [inv_div] at h

lemma single_bounds (hx : x ∈ unit) : single A i x ∈ Icc (1-A.g) 1 := by
  have hl := len_ge ha i hx
  refine ⟨(S_bounds ha hl).1.trans ?_, B_le_one _ _ _⟩
  unfold System.S
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact mul_le_of_le_one_left (Bpos ha i hl).le ((regular ha).others_bound i hl).2

lemma single_slope (ht : t ∈ unit) : Slope t (single A i) := by
  have h : Icc 0 t ⊆ unit := Icc_subset_Icc le_rfl ht.2
  have hc := ((regular ha).bound.B_lipschitz i).continuous.comp_continuousOn (ha.2.2.2.1 i).1
  exact ⟨ht, (hc.mono h).intervalIntegrable_of_Icc ht.1, fun _ hx =>
    ⟨(sub_nonneg.mpr ha.2.2.1.2.le).trans (single_bounds ha i (h hx)).1,
      (single_bounds ha i (h hx)).2⟩⟩

lemma single_time (hx : x ∈ unit) : A.time (prim (single A i) x) = A.length i x := by
  have h := (single_slope ha i (show (1:ℝ) ∈ unit from ⟨zero_le_one, le_rfl⟩)).maps hx
  apply (clock_strict ha).injOn (time_nonneg ha h) (len_ge ha i hx)
  rw [(time_spec ha h).2]
  have hc : Continuous (clock A) :=
    intervalIntegral.continuous_primitive (S_cont ha).intervalIntegrable _
  have hi : Icc 0 x ⊆ unit := Icc_subset_Icc le_rfl hx.2
  have eq : (∫ z in (0:ℝ)..x, single A i z) =
      clock A (A.length i x)/A.g - clock A (A.length i 0)/A.g := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      ((hc.comp_continuousOn ((ha.2.2.2.1 i).1.mono hi)).div_const _) ?_
      (single_slope ha i hx).int
    intro z hz
    have hz' : z ∈ Ioo (0:ℝ) 1 := ⟨hz.1,hz.2.trans_le hx.2⟩
    have hS := S_cont ha
    have hd : HasDerivAt (clock A) (A.S (A.length i z)) (A.length i z) :=
      intervalIntegral.integral_hasDerivAt_right (hS.intervalIntegrable _ _)
        hS.stronglyMeasurable.stronglyMeasurableAtFilter hS.continuousAt
    have hl := others_pos ha i (len_ge ha i (Ioo_subset_Icc_self hz'))
    have hg := ha.2.2.1.1
    convert (hd.comp z (length_deriv ha i hz')).div_const A.g using 1
    · rw [show A.S (A.length i z) = A.others i (A.length i z) * A.B i (A.length i z)
        from (Finset.prod_erase_mul _ (fun j => A.B j _) (Finset.mem_univ i)).symm]
      dsimp [single]
      field_simp
  rw [prim, eq, (ha.2.2.2.1 i).2.2.1, show clock A 0 = 0 by simp [clock], zero_div,
    sub_zero, mul_div_cancel₀ _ ha.2.2.1.1.ne']

lemma single_hazard (hx : x ∈ unit) :
    (∫ s in x..1, rate (A.ρ i) A.F (single A i) s) = -log (single A i x) := by
  have hl := (ha.2.2.2.1 i).2.1
  have h1 : (1:ℝ) ∈ unit := ⟨zero_le_one, le_rfl⟩
  have hi : uIcc x (1:ℝ) ⊆ unit := by
    rw [uIcc_of_le hx.2]
    exact Icc_subset_Icc hx.1 le_rfl
  have eq := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := hazard A i) (f' := fun z => A.g / A.others i (A.length i z))
    ((ha.2.2.2.1 i).1.mono hi)
    (by rw [min_eq_left hx.2, max_eq_right hx.2]
        exact fun z hz => length_deriv ha i ⟨hx.1.trans_lt hz.1, hz.2⟩)
    (by rw [min_eq_left hx.2, max_eq_right hx.2]
        exact fun z hz => (div_pos ha.2.2.1.1
          (others_pos ha i (len_ge ha i ⟨hx.1.trans hz.1.le,hz.2.le⟩))).le)
  have hB : A.B i (A.length i 1) = 1 := by
    have hz (u : ℝ) : pos (A.length i (A.Q i u) - A.length i 1) = 0 :=
      max_eq_right (sub_nonpos.mpr (hl.monotoneOn (Key.score_unit A ha.2.1 i u) h1
        (Key.score_unit A ha.2.1 i u).2))
    simp [System.B, hz]
  rw [hazard_integral ha i (len_ge ha i hx) (hl.monotoneOn hx h1 hx.2),
    hB, log_one, zero_sub] at eq
  refine Eq.trans ?_ eq
  apply intervalIntegral.integral_congr
  intro z hz
  have hd : density A i (A.length i z) = A.ρ i z := by
    unfold density tail System.ρ prob
    congr 1
    ext r
    exact hl.lt_iff_lt (hi hz) (Key.score_unit A ha.2.1 i r)
  dsimp [rate, hazard, System.F]
  rw [single_time ha i (hi hz), hd,
    show A.S (A.length i z) = A.others i (A.length i z) * A.B i (A.length i z)
      from (Finset.prod_erase_mul _ (fun j => A.B j _) (Finset.mem_univ i)).symm]
  ring


lemma single_sub (d : Data (A.ρ i) G M) (hG : ∀ y ∈ unit, G y ≤ A.F y)
    (ht : t ∈ unit) (hx : x ∈ Icc 0 t) :
    single A i x ≤ step (A.ρ i) G t 0 (single A i) x := by
  have hx' : x ∈ unit := ⟨hx.1, hx.2.trans ht.2⟩
  have h := single_slope ha i (show (1:ℝ) ∈ unit from ⟨zero_le_one, le_rfl⟩)
  have hi := d.rate_int h
  have hf : IntervalIntegrable (rate (A.ρ i) A.F (single A i)) volume 0 1 :=
    d.anti.intervalIntegrable.mul_continuousOn (by
      rw [uIcc_of_le zero_le_one]
      exact (F_cont ha).comp h.cont h.maps)
  have hpos : 0 < single A i x := Bpos ha i (len_ge ha i hx')
  rw [step, neg_zero, zero_sub, ← log_le_iff_le_exp hpos, le_neg, ← single_hazard ha i hx']
  refine (intervalIntegral.integral_mono_interval le_rfl hx.2 ht.2 ?_
    (subint hi hx.1 hx'.2 le_rfl)).trans (intervalIntegral.integral_mono_on hx'.2
      (subint hi hx.1 hx'.2 le_rfl) (subint hf hx.1 hx'.2 le_rfl) ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (d.rate_bounds h ⟨hx.1.trans hs.1.le, hs.2⟩).1
  · intro s hs
    exact mul_le_mul_of_nonneg_left (hG _ (h.maps ⟨hx.1.trans hs.1, hs.2⟩)) (d.bounds _).1

lemma cut_bounds (hp : p.valid A.g) (hb : p.between A.g A.F) (hθ : θ ∈ unit)
    (s : State (A.ρ i) (p.interp A.F θ) t 0 u)
    (h : Dominates (A.ρ i) (p.interp A.F θ) t 0 u)
    (hx : x ∈ Icc 0 t) :
    u.w x ∈ Icc (1-A.g) 1 ∧ u.Y x ∈ Icc ((1-A.g)*x) x := by
  have ht := s.slope.time
  have hG (y) (hy : y ∈ unit) : p.interp A.F θ y ≤ A.F y := by
    unfold Weights.interp
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr (hb _ hy).2.1) hθ.2]
  have low (z) (hz : z ∈ Icc 0 t) : 1-A.g ≤ u.w z :=
    (single_bounds ha i ⟨hz.1, hz.2.trans ht.2⟩).1.trans
      (h _ (single_slope ha i ht) (fun _ => single_sub ha i (interp_data ha i hp hb hθ)
        hG ht) _ hz)
  rw [s.primitive hx]
  refine ⟨⟨low x hx, (s.slope.range hx).2⟩, ?_, (s.slope.prim_bounds hx).2⟩
  have hi := intervalIntegral.integral_mono_on hx.1 (intervalIntegrable_const (c := 1-A.g))
    (subint s.slope.int le_rfl hx.1 hx.2) (fun z hz => low z ⟨hz.1, hz.2.trans hx.2⟩)
  rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hi

omit ha

structure FamilyState (ρ G : Fn) (u : ℝ → Cut) : Prop where
  state : ∀ t ∈ unit, State ρ G t 0 (u t)
  dom : ∀ t ∈ unit, Dominates ρ G t 0 (u t)

lemma Data.family (d : Data ρ G M) : ∃ u, FamilyState ρ G u := by
  have h (t) : ∃ u, t ∈ unit → State ρ G t 0 u ∧ Dominates ρ G t 0 u := by
    by_cases ht : t ∈ unit
    · obtain ⟨u,hu⟩ := d.exists_state ht (le_refl 0)
      exact ⟨u,fun _ => hu⟩
    exact ⟨⟨id,id⟩,fun h => False.elim (ht h)⟩
  choose u hu using h
  exact ⟨u,fun t ht => (hu t ht).1,fun t ht => (hu t ht).2⟩

lemma FamilyState.unique {f : ℝ → Cut} (s : FamilyState ρ G f) (d : Data ρ G M)
    (hρ : IsTail ρ) (ht : t ∈ unit) (h : v.solves ρ G t) :
    EqOn v.Y (f t).Y (Icc 0 t) ∧ EqOn v.w (f t).w (Icc 0 t) := by
  have p := pair_of_dom (s.state t ht) (s.dom t ht) (d.state ht h) le_rfl
  have eq : EqOn v.w (f t).w (Icc 0 t) := by
    intro x hx
    have H := p.slope_diff d hρ d.pos.le hx
    rw [zero_div, sub_nonpos] at H
    exact le_antisymm (p.le x hx) H
  refine ⟨?_, eq⟩
  intro x hx
  rw [p.right.primitive hx, p.left.primitive hx]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx.1]
  exact eq.mono (Icc_subset_Icc le_rfl hx.2)

end Sharp.Windows.Variation
