module

public import ProphetSecretary.Proofs.Windows.VariationInverse
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Calculus.DSlope

/-! Compactness and differentiation of scaled differences. We only need a
subsequence, as we use these differences at times where the scalar
contribution has already been shown to be differentiable. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Variation
open Percentile

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

lemma select {g : ℕ → Fn} (hM : 0 ≤ M) (h : ∀ n, Bound (g n) 0 t M)
    (hb : ∀ n, ∀ x ∈ Icc 0 t, |g n x| ≤ M) :
    ∃ (j : ℕ → ℕ) (D : Fn), StrictMono j ∧
      ∀ x ∈ Icc 0 t, Tendsto (fun n => g (j n) x) atTop (𝓝 (D x)) := by
  let I := Icc (0:ℝ) t
  let F : ℕ → BoundedContinuousFunction I ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨I.domRestrict (g n), ((h n).lip hM).to_restrict.continuous⟩
  have H := BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc (range F)
    (by rintro _ x ⟨n,rfl⟩; exact abs_le.mp (hb n x x.2)) (by
      refine Metric.equicontinuous_of_continuity_modulus (fun r => M*r)
        (by simpa [Pi.mul_def] using (continuousAt_const (y := M)).mul (continuousAt_id (x := (0:ℝ))) |>.tendsto) _ ?_
      rintro x y ⟨_,n,rfl⟩
      exact ((h n).lip hM).to_restrict.dist_le_mul x y)
  obtain ⟨L,_,j,hj,hL⟩ := H.tendsto_subseq (x := F) (fun n => subset_closure (mem_range_self n))
  refine ⟨j,fun x => if hx : x ∈ I then L ⟨x,hx⟩ else 0,hj,?_⟩
  intro x hx
  simp only [dite_eq_left (show x ∈ I from hx)]
  exact tendsto_pi_nhds.mp (BoundedContinuousFunction.continuous_coe.continuousAt.tendsto.comp hL)
    ⟨x,hx⟩

lemma scaled_comp {q r : ℕ → ℝ} (h : HasDerivAt w b x) (hq : Tendsto q atTop (𝓝 x))
    (hl : Tendsto (fun n => (x-q n)/r n) atTop (𝓝 y)) :
    Tendsto (fun n => (w x - w (q n))/r n) atTop (𝓝 (b*y)) := by
  have hd := (continuousAt_dslope_same.mpr h.differentiableAt).tendsto.comp hq
  rw [dslope_same,h.deriv] at hd
  refine (hd.mul hl).congr' (Eventually.of_forall fun n => ?_)
  dsimp
  have eq := sub_smul_dslope w x (q n)
  rw [smul_eq_mul] at eq
  rw [show w x - w (q n) = -((q n-x)*dslope w x (q n)) by rw [eq]; ring]
  ring

lemma dominated_int {g : ℕ → Fn} (ht : 0 ≤ t) (h : ∀ n, IntervalIntegrable (g n) volume 0 t)
    (hb : ∀ n, ∀ x ∈ Icc 0 t, |g n x| ≤ M)
    (hl : ∀ᵐ x ∂volume.restrict (Icc 0 t), Tendsto (fun n => g n x) atTop (𝓝 (w x))) :
    IntervalIntegrable w volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  refine (integrable_const M).mono' (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (h n)).1) hl) ?_
  filter_upwards [hl,ae_restrict_mem measurableSet_Icc] with x hx hxt
  rw [Real.norm_eq_abs]
  exact le_of_tendsto hx.abs (Eventually.of_forall fun n => hb n x hxt)

def delta (u v : Cut) (c x : ℝ) := (u.Y x - v.Y x)/c

structure Perturbation (ρ G : Fn) (M t : ℝ) (u : Cut) (k : ℕ → ℝ) (V : ℕ → Cut) : Prop where
  pos : ∀ n, 0 < k n
  upper : ∀ n, k n ≤ M
  pair : ∀ n, Pair ρ G t (k n) u (V n)
  small : Tendsto k atTop (𝓝 0)

structure Response (ρ G : Fn) (M t : ℝ) (u : Cut) (k : ℕ → ℝ) (V : ℕ → Cut) (D : Fn)
    : Prop extends Perturbation ρ G M t u k V where
  limit : ∀ x ∈ Icc 0 t, Tendsto (fun n => delta u (V n) (k n) x) atTop (𝓝 (D x))

variable {k : ℕ → ℝ} {V : ℕ → Cut} {D : Fn}

lemma Perturbation.extract (h : Perturbation ρ G M t u k V) (d : Data ρ G M) (hρ : IsTail ρ) :
    ∃ j D, StrictMono j ∧ Response ρ G M t u (k ∘ j) (V ∘ j) D := by
  let g (n : ℕ) := delta u (V n) (k n)
  have bd (n) : Bound (g n) 0 t (C M) := by
    intro x hx y hy hxy
    dsimp [g,delta]
    rw [← sub_div,abs_div,abs_of_pos (h.pos n), div_le_iff₀ (h.pos n)]
    exact ((h.pair n).bound d hρ (h.upper n) _ hx _ hy hxy).trans_eq (by ring)
  have ub (n) (x) (hx : x ∈ Icc 0 t) : |g n x| ≤ C M := by
    dsimp [g,delta]
    rw [abs_div,abs_of_pos (h.pos n),div_le_iff₀ (h.pos n),mul_comm]
    exact (h.pair n).dist d hρ (h.upper n) hx
  obtain ⟨j,D,hj,hD⟩ := select (Cpos _).le bd ub
  exact ⟨j,D,hj,⟨fun n => h.pos _,fun n => h.upper _,fun n => h.pair _,
    h.small.comp hj.tendsto_atTop⟩,hD⟩

def scaled (ρ w : Fn) (u v : Cut) (c x : ℝ) :=
  (charge ρ w u x - charge ρ w v x)/c

def integrand (ρ z : Fn) (u : Cut) (D : Fn) (x : ℝ) := ρ x * z (u.Y x) * D x

namespace Response
variable (h : Response ρ G M t u k V D) (d : Data ρ G M) (hρ : IsTail ρ)

include h

lemma state : State ρ G t 0 u := (h.pair 0).left

lemma Y_lim (hx : x ∈ Icc 0 t) : Tendsto (fun n => (V n).Y x) atTop (𝓝 (u.Y x)) := by
  have H := tendsto_const_nhds (x := u.Y x) |>.sub ((h.limit _ hx).mul h.small)
  rw [mul_zero,sub_zero] at H
  refine H.congr' (Eventually.of_forall fun n => ?_)
  dsimp [delta]
  rw [div_mul_cancel₀ _ (h.pos n).ne', sub_sub_cancel]

include d

lemma scaled_int (hw : ContinuousOn w unit) (n) :
    IntervalIntegrable (scaled ρ w u (V n) (k n)) volume 0 t :=
  ((h.state.charge_int d hw).sub ((h.pair n).right.charge_int d hw)).div_const _

lemma scaled_limit (hw : ∀ᵐ x : ℝ, x ∈ unit → HasDerivAt w (z x) x) :
    ∀ᵐ x ∂volume.restrict (Icc 0 t), Tendsto (fun n => scaled ρ w u (V n) (k n) x)
      atTop (𝓝 (integrand ρ z u D x)) := by
  filter_upwards [h.state.pull d hw, ae_restrict_mem measurableSet_Icc] with x hdx hx
  have H := (tendsto_const_nhds (x := ρ x)).mul (scaled_comp hdx (h.Y_lim hx) (h.limit _ hx))
  rw [← mul_assoc] at H
  exact H.congr' (Eventually.of_forall fun n => by dsimp [scaled,charge]; ring)

include hρ

lemma scaled_bound {K : NNReal} (hw : LipschitzOnWith K w unit) (n) (hx : x ∈ Icc 0 t) :
    |scaled ρ w u (V n) (k n) x| ≤ K * C M := by
  have H := hw.dist_le_mul _ (h.state.maps hx) _ ((h.pair n).right.maps hx)
  rw [Real.dist_eq,Real.dist_eq] at H
  rw [scaled,charge,charge,← mul_sub,abs_div,abs_of_pos (h.pos n), div_le_iff₀ (h.pos n),
    abs_mul,abs_of_nonneg (d.bounds x).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (d.bounds x).2).trans
    (H.trans ((mul_le_mul_of_nonneg_left ((h.pair n).dist d hρ (h.upper n) hx)
      K.coe_nonneg).trans_eq (by ring)))

lemma integral_limit {K : NNReal} (hw : LipschitzOnWith K w unit)
    (hz : ∀ᵐ x : ℝ, x ∈ unit → HasDerivAt w (z x) x)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    Tendsto (fun n => ∫ x in a..b, scaled ρ w u (V n) (k n) x) atTop
      (𝓝 (∫ x in a..b, integrand ρ z u D x)) := by
  have sub := Icc_subset_Icc ha hb
  exact uniform_limit hab (fun n => subint (h.scaled_int d hw.continuousOn n) ha hab hb)
    (fun n _ hx => h.scaled_bound d hρ hw n (sub hx))
    (ae_mono (Measure.restrict_mono sub le_rfl) (h.scaled_limit d hz))

end Response

end Sharp.Windows.Variation
