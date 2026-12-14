module

public import ProphetSecretary.Proofs.FO.PolygonMesh
public import ProphetSecretary.Proofs.FO.PolygonAverage
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Polygon

variable (g : Polygon) (p : LocalScore) (T' : ℝ → ℝ)
  (hT : AntitoneOn T' (Ici 0)) (hr : MapsTo T' (Ici 0) unitI)
  (hm : (∫ x in Ioi (0:ℝ), T' x) = 1)
  (hpre : ∀ s ≥ 0, (∫ x in (0:ℝ)..s, T' x) ≤ g.F s)

include hm in
lemma int_profile : IntegrableOn T' (Ioi 0) := by
  by_contra h
  rw [integral_undef h] at hm
  norm_num at hm

include hT hr hm in
/-- The scored profile minus its Lipschitz majorant is increasing.
This gives measurability on the half-line, even at discontinuities of y and T'. -/
lemma int_objective : IntegrableOn (fun x => p.f x (T' x)) (Ioi 0) := by
  let f (x : ℝ) := p.f x (T' x) - T' x * lip p
  have hf : MonotoneOn f (Ici 0) := by
    intro x hx y hy h
    have hu := (score_lip p hx (hr hy).1 (hT hx hy h) (hr hx).2).2
    have hv := score_mono p (hr hy) hx hy h
    unfold f
    linarith only [hu,hv]
  have hg : Monotone (fun x : ℝ => f (max 0 x)) :=
    fun _ _ h => hf (le_max_left _ _) (le_max_left _ _) (max_le_max_left _ h)
  have ih : Integrable (fun x => T' x * lip p) (volume.restrict (Ioi 0)) :=
    (int_profile T' hm).integrable.mul_const _
  refine ih.mono' ((hg.measurable.aestronglyMeasurable.add ih.1).congr ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [f, max_eq_right (mem_Ioi.mp hx).le]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h := (mem_Ioi.mp hx).le
    have b := score_lip p h le_rfl (hr h).1 (hr h).2
    simp only [score_zero, sub_zero] at b
    rw [norm_of_nonneg b.1]
    exact b.2

include hT hr in
/-- A mesh cell average lies between the two endpoint heights. -/
lemma mean_height {s x : ℝ} (hs : 0 ≤ s) (h : s < x) :
    ∃ t ∈ unitI, T' x ≤ t ∧ t ≤ T' s ∧ (∫ w in s..x, T' w) = (x-s)*t := by
  have hx := hs.trans h.le
  let t := (∫ w in s..x, T' w)/(x-s)
  have int : IntervalIntegrable T' volume s x :=
    (hT.mono (by rw [uIcc_of_le h.le]; exact fun w hw => hs.trans hw.1)).intervalIntegrable
  have lower : T' x ≤ t := by
    apply (le_div_iff₀ (sub_pos.mpr h)).mpr
    rw [mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on h.le intervalIntegrable_const int
      (fun w hw => hT (hs.trans hw.1) hx hw.2)
  have upper : t ≤ T' s := by
    apply (div_le_iff₀ (sub_pos.mpr h)).mpr
    rw [mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on h.le int intervalIntegrable_const
      (fun w hw => hT hs (hs.trans hw.1) hw.1)
  exact ⟨t, ⟨(hr hx).1.trans lower,upper.trans (hr hs).2⟩, lower, upper,
    (mul_div_cancel₀ _ (sub_pos.mpr h).ne').symm⟩

lemma int_between {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0))
    {s x : ℝ} (hs : 0 ≤ s) (h : s ≤ x) : IntervalIntegrable f volume s x :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
    (hi.mono_set (fun _ hw => hs.trans_lt hw.1))

include hT hr hm in
lemma mean_error {s x t : ℝ} (hs : 0 ≤ s) (h : s < x)
    (ht : t ∈ unitI) (htx : T' x ≤ t) (hts : t ≤ T' s) :
    (∫ w in s..x, p.f w (T' w)) ≤
      raw p x t - raw p s t + (x-s)*((T' s-T' x)*lip p) := by
  rw [raw_diff p hs h.le ht, ← smul_eq_mul, ← intervalIntegral.integral_const,
    ← intervalIntegral.integral_add (int_score p hs h.le ht) intervalIntegrable_const]
  apply intervalIntegral.integral_mono_on h.le
    (int_between (int_objective p T' hT hr hm) hs h.le)
    ((int_score p hs h.le ht).add intervalIntegrable_const)
  intro w hw
  have hw' := hs.trans hw.1
  have h₁ := (score_lip p hw' (hr hw').1 (hT hs hw' hw.1) (hr hs).2).1
  have h₂ := (score_lip p hw' ht.1 hts (hr hs).2).2
  have h₃ := mul_le_mul_of_nonneg_right (sub_le_sub_left htx (T' s)) (lip_pos p).le
  linarith only [h₁,h₂,h₃]

include hT hr hm hpre in
/-- Restore the missing mass with a final constant block beyond the cutoff.
Using T'(L) in place of its left limit also gives a nonincreasing extension.
Only a lower estimate on the extended score is needed, since the finite
cutoff integrals converge to the objective. -/
lemma restore {L : ℝ} (hL : g.x g.m ≤ L) :
    ∃ e ≥ g.x g.m, ∃ (n : ℕ) (t z : ℝ),
      Mesh g (g.avg p) e n L (∫ w in (0:ℝ)..L, T' w) t z ∧ t ≤ T' L ∧ 0 ≤ z := by
  have h := zero_le_one.trans (g.last.trans hL)
  let m := ∫ w in (0:ℝ)..L, T' w
  have hm' : m ≤ 1 := (hpre L h).trans_eq (g.flat L hL)
  rcases hm'.eq_or_lt with he|hl
  · have eq : (∫ w in (0:ℝ)..L, T' w) = g.F L := he.trans (g.flat L hL).symm
    rw [eq]
    exact ⟨L,hL,0,0,0,.stop,(hr h).1,le_rfl⟩
  have hp : 0 < T' L := by
    by_contra! h0
    have zero : (∫ w in Ioi L, T' w) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro w hw
      have hw' := h.trans (mem_Ioi.mp hw).le
      exact ((hT h hw' (mem_Ioi.mp hw).le).trans h0).antisymm (hr hw').1
    have i := int_profile T' hm
    have b := intervalIntegral.integral_interval_add_Ioi i (i.mono_set (Ioi_subset_Ioi h))
    rw [zero,add_zero,hm] at b
    exact hl.ne b
  let e := L + (1-m)/T' L
  have hle : L < e := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hl) hp)
  have he := hL.trans hle.le
  have eq : m + (e-L)*T' L = g.F e := by
    rw [g.flat _ he]
    unfold e
    rw [add_sub_cancel_left,div_mul_cancel₀ _ hp.ne']
    ring
  refine ⟨e,he,1,T' L,_, Mesh.step (z := 0) h hle (hpre L h) hp.le (hr h).2 ?_, le_rfl, ?_⟩
  · change Mesh _ _ _ _ _ (m + (e-L)*T' L) _ _
    rw [eq]
    exact .stop
  · rw [g.avg_tail p he,g.avg_tail p hL,raw_diff p h hle.le (hr h),add_zero]
    apply intervalIntegral.integral_nonneg hle.le
    intro w hw
    simpa using (score_lip p (h.trans hw.1) le_rfl (hr h).1 (hr h).2).1

include hT hr hm hpre in
/-- Approximate on a mesh of width δ. The errors telescope because T'
is decreasing. The primitive of the averaged score also telescopes, by
the increasing-differences argument in credit_mono. The mesh need not
contain the polygon nodes since prefix feasibility holds at every mesh
node and the upper bound covers all partial cells. -/
lemma approximate {L δ : ℝ} (hL : g.x g.m ≤ L) (hd : 0 < δ)
    (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hlen : L-s = n*δ) :
    ∃ e ≥ g.x g.m, ∃ (k : ℕ) (t z : ℝ),
      Mesh g (g.avg p) e k s (∫ w in (0:ℝ)..s, T' w) t z ∧ t ≤ T' s ∧
      (∫ w in s..L, p.f w (T' w)) ≤ z + (g.avg p s t - raw p s t) +
        δ*((T' s - T' L)*lip p) := by
  induction n generalizing s with
  | zero =>
    have eq : L = s := by simpa [sub_eq_zero] using hlen
    subst s
    obtain ⟨e,he,k,t,z,h,hu,hz⟩ := g.restore p T' hT hr hm hpre hL
    exact ⟨e,he,k,t,z,h,hu,by simpa [g.avg_tail p hL]⟩
  | succ n ih =>
    let x := s+δ
    have h : s < x := lt_add_of_pos_right s hd
    have hx := hs.trans h.le
    have len : L-x = n*δ := by push_cast at hlen; unfold x; linarith
    have hxl : x ≤ L := sub_nonneg.mp (len.ge.trans' (by positivity))
    obtain ⟨e,he,k,v,z,rest,hv,b⟩ := ih hx len
    obtain ⟨t,ht,htx,hts,mean⟩ := mean_height T' hT hr hs h
    have htv := hv.trans htx
    have i := int_profile T' hm
    rw [← intervalIntegral.integral_add_adjacent_intervals (int_between i le_rfl hs)
      (int_between i hs h.le),mean] at rest
    refine ⟨e,he,k+1,t,_, Mesh.step hs h (hpre s hs) htv ht.2 rest, hts, ?_⟩
    have j := int_objective p T' hT hr hm
    rw [← intervalIntegral.integral_add_adjacent_intervals (int_between j hs h.le)
      (int_between j hx hxl)]
    have cr := g.credit_mono p hx ⟨rest.valid.2,htv.trans ht.2⟩ ht htv
    have err := mean_error p T' hT hr hm hs h ht htx hts
    rw [show x-s = δ by unfold x; ring] at err
    linarith only [err,cr,b]

end Sharp.FO.Polygon
