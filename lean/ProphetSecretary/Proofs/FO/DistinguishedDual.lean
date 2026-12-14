module

public import ProphetSecretary.Proofs.FO.DistinguishedMoment

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Big
open Polygon Arrival

variable {n : ℕ} {X : Family n} {a : Fin n → ℝ} (p : LocalScore)

def psi (u : ℝ) := u+(1-u)*log (1-u)
def theta (β : ℝ) := β/(1+β)
def intercept (β y : ℝ) := (1+β)*psi (theta β*y)
def compactY := ∃ L ≥ 0, ∀ x > L, p.y x = 0

lemma theta_mem {β y : ℝ} (hb : 0 ≤ β) (hy : y ∈ unitI) : theta β*y ∈ Ico 0 1 := by
  have hp : 0 < 1+β := by linarith
  have hn : 0 ≤ theta β := div_nonneg hb hp.le
  exact ⟨mul_nonneg hn hy.1,(mul_le_of_le_one_right hn hy.2).trans_lt
    ((div_lt_one hp).mpr (by linarith))⟩

lemma tangent {u : ℝ} (hu : u < 1) (h : ℝ) :
    1-exp (-h) ≤ (1-u)*h + psi u := by
  have hp := sub_pos.mpr hu
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-h-log (1-u))) hp.le
  rw [exp_sub,exp_log hp,div_mul_cancel₀ _ hp.ne'] at e
  unfold psi
  linarith only [e]

lemma tangent_weighted {β y : ℝ} (hb : 0 ≤ β) (hy : y ∈ unitI) (h : ℝ) :
    (1+β)*(1-exp (-h)) ≤ (1+β*(1-y))*h + intercept β y := by
  have hp : 0 < 1+β := by linarith
  have b := mul_le_mul_of_nonneg_left (tangent (theta_mem hb hy).2 h) hp.le
  apply b.trans
  rw [intercept,mul_add,← mul_assoc,show (1+β)*(1-theta β*y) = 1+β*(1-y) by
    unfold theta; field_simp; ring]

lemma y_integrable (hc : compactY p) (f : ℝ → ℝ) (hf : Measurable f)
    (hfc : ContinuousOn f unitI) (h0 : f 0 = 0) :
    IntegrableOn (fun x => f (p.y x)) (Ioi 0) := by
  obtain ⟨L,hL,h⟩ := hc
  rw [← Ioc_union_Ioi_eq_Ioi hL,integrableOn_union]
  constructor
  · obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
    apply (integrable_const C).mono' ((hf.comp (y_meas p)).aestronglyMeasurable.congr ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hC _ (p.hy hx.1.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact congrArg (fun z => f (p.y z)) (max_eq_right hx.1.le)
  · apply integrableOn_zero.congr_fun _ measurableSet_Ioi
    exact fun x hx => (congrArg f (h x hx) |>.trans h0).symm

lemma intercept_int (hc : compactY p) {β : ℝ} (hb : 0 ≤ β) :
    IntegrableOn (fun x => intercept β (p.y x)) (Ioi 0) := by
  apply y_integrable p hc
  · unfold intercept psi
    fun_prop
  · have h : ContinuousOn (fun y => 1-theta β*y) unitI :=
      continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
    exact continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).add
      (h.mul (h.log (fun _ hy => (sub_pos.mpr (theta_mem hb hy).2).ne'))))
  · simp [intercept,psi]

def interceptInt (β : ℝ) := ∫ x in Ioi (0:ℝ), intercept β (p.y x)

lemma per_label (hX : Regular X) (ha : Speeds a) (hc : compactY p)
    (i : Fin n) {β : ℝ} (hb : β ∈ Icc 0 p.B) :
    (1+β)*a i*(load X p.a a i-1) ≤
      (∫ x in Ioi (0:ℝ), part X a i (marginal p) x) + interceptInt p β -
        (a i + (1-p.cost*p.a)*(β*a i)) := by
  obtain ⟨il,el⟩ := reciprocal_load hX ha p.ha i
  have hi := (part_swap p hX ha i _ (wrapped_linear p hX a i β) (linear_bdd p hb)).1
  have ii := intercept_int p hc hb.1
  have eq := integral_mono_ae (il.integrable.const_mul (1+β)) (hi.integrable.add ii.integrable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' := (mem_Ioi.mp hx).le
      simp only [Pi.add_apply,part_linear p i β hx']
      exact tangent_weighted hb.1 (p.hy hx') _)
  rw [integral_const_mul,el,integral_add' hi ii] at eq
  unfold interceptInt
  linarith only [eq,part_bound p hX ha i hb]

/-- The dual estimate before bounding the tangent intercepts uniformly,
free-order.tex:1120–1184. -/
theorem dual_big (hX : Regular X) (ha : Speeds a) (hc : compactY p) (β : Fin n → ℝ)
    (hb : ∀ i, β i ∈ Icc 0 p.B) :
    (∑ i, (1+β i)*a i*(load X p.a a i-1)) ≤
      -1-(1-p.cost*p.a)*(∑ i, β i*a i) + (∑ i, interceptInt p (β i)) +
        (∫ x in Ioi (0:ℝ), p.f x (profile X a x)) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => per_label p hX ha hc i (hb i))
  have hi (i : Fin n) := (part_swap p hX ha i _ (wrapped_marginal p hX a i) (marginal_bdd p)).1
  have eq : (∑ i, ∫ x in Ioi (0:ℝ), part X a i (marginal p) x) =
      ∫ x in Ioi (0:ℝ), p.f x (profile X a x) := by
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    exact setIntegral_congr_fun measurableSet_Ioi (fun _ hx => part_sum p hX ha hx)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,eq,ha.2,
    ← Finset.mul_sum] at h
  linarith only [h]

end Sharp.FO.Big
