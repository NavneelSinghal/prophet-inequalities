module

public import ProphetSecretary.Model
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Order.Filter.Germ.Basic

/-!
For the projection step in finite-horizons.tex, we perturb a finite list
of real numbers while preserving each polynomial relation eventually.
The first ingredient is the persistence of a simple real root.
-/

@[expose] public section
noncomputable section

namespace Sharp.IID.Perturb
open Polynomial Filter Set
open scoped Topology

private lemma poly_cont (q : ℝ[X]) : Continuous (fun x => q.eval x) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    exact continuous_const.mul (continuous_id.pow n)

/-- On every sufficiently small interval about a simple root the endpoint
values have opposite signs. Factor out X - x to see this without derivatives
of the perturbations. -/
private lemma opposite {p : ℝ[X]} {x : ℝ} (hx : p.eval x = 0)
    (hd : (derivative p).eval x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo (0:ℝ) ε, p.eval (x - t) * p.eval (x + t) < 0 := by
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from hx)
  have hq : q.eval x ≠ 0 := by
    simpa [derivative_mul, derivative_X_sub_C] using hd
  let f := fun t => q.eval (x - t) * q.eval (x + t)
  have hf : Continuous f := ((poly_cont q).comp (continuous_const.sub continuous_id)).mul
    ((poly_cont q).comp (continuous_const.add continuous_id))
  have hf0 : 0 < f 0 := by simpa [f, pow_two] using sq_pos_of_ne_zero hq
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t :=
    eventually_nhdsWithin_of_eventually_nhds (hf.continuousAt.eventually_const_lt hf0)
  obtain ⟨t,ht,ht'⟩ := (he.and (Ioo_mem_nhdsGT hε)).exists
  refine ⟨t, ht', ?_⟩
  rw [eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C]
  calc
    _ = -(t^2 * f t) := by unfold f; ring
    _ < 0 := neg_neg_of_pos (mul_pos (sq_pos_of_pos ht'.1) ht)

/-- For pointwise convergent continuous functions, select a root tending to
the given simple root. Pick the closest root in a fixed compact interval. -/
private lemma select_root {p : ℝ[X]} {x : ℝ} (hx : p.eval x = 0)
    (hd : (derivative p).eval x ≠ 0) {f : ℕ → ℝ → ℝ} (hc : ∀ n, Continuous (f n))
    (hl : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (p.eval y))) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 x) ∧ ∀ᶠ n in atTop, f n (u n) = 0 := by
  let S := fun n => Icc (x - 1) (x + 1) ∩ {y | f n y = 0}
  have close : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∃ y ∈ S n, dist y x < ε := by
    intro ε hε
    obtain ⟨t,⟨ht,ht'⟩,hneg⟩ := opposite hx hd (lt_min hε zero_lt_one)
    have hlt : x - t ≤ x + t := by linarith
    filter_upwards [((hl (x-t)).mul (hl (x+t))).eventually_lt_const hneg] with n hn
    obtain ⟨y,hy,hy'⟩ : ∃ y ∈ Icc (x - t) (x + t), f n y = 0 := by
      rcases mul_neg_iff.mp hn with h | h
      · exact intermediate_value_Icc' hlt (hc n).continuousOn ⟨h.2.le,h.1.le⟩
      · exact intermediate_value_Icc hlt (hc n).continuousOn ⟨h.1.le,h.2.le⟩
    obtain ⟨hε',h1⟩ := lt_min_iff.mp ht'
    obtain ⟨hl,hu⟩ := hy
    refine ⟨y,⟨⟨by linarith, by linarith⟩,hy'⟩,?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have choose : ∀ n, ∃ y, (S n).Nonempty →
      y ∈ S n ∧ IsMinOn (fun z => dist z x) (S n) y := by
    intro n
    by_cases h : (S n).Nonempty
    · have hS : IsCompact (S n) := isCompact_Icc.inter_right (isClosed_eq (hc n) continuous_const)
      obtain ⟨y,hy,hm⟩ := hS.exists_isMinOn h
        (continuous_id.dist (continuous_const (y := x))).continuousOn
      exact ⟨y,fun _ => ⟨hy,hm⟩⟩
    · exact ⟨x, fun he => (h he).elim⟩
  choose u hu using choose
  refine ⟨u,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε hε
    filter_upwards [close ε hε] with n hn
    obtain ⟨y,hy,hxy⟩ := hn
    exact ((hu n ⟨y,hy⟩).2 hy).trans_lt hxy
  · filter_upwards [close 1 zero_lt_one] with n hn
    obtain ⟨y,hy,_⟩ := hn
    exact (hu n ⟨y,hy⟩).1.2

/-- The ring of sequences modulo eventual equality. -/
abbrev Seq := Germ (atTop : Filter ℕ) ℝ

theorem representative (x : Seq) : ∃ f : ℕ → ℝ, (f : Seq) = x :=
  Germ.inductionOn x (fun f => ⟨f,rfl⟩)

variable {K : Type} [Field K] [Algebra K ℝ]

/-- Every element is sent to a sequence converging to its given real value.
Addition and multiplication of any fixed pair are preserved eventually. -/
structure Motion (K : Type) [Field K] [Algebra K ℝ] where
  hom : K →+* Seq
  lim : ∀ a, (hom a).Tendsto (𝓝 (algebraMap K ℝ a))

/-- Choose representative functions for the varying polynomial. Their values
at a moving argument represent exactly the polynomial evaluated in the ring
of sequences modulo eventual equality. -/
private lemma polynomial_functions (m : Motion K) (p : K[X]) :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧
      (∀ y : ℝ, Tendsto (fun n => f n y) atTop (𝓝 (aeval y p))) ∧
      ∀ u : ℕ → ℝ, ((fun n => f n (u n)) : Seq) = eval₂RingHom m.hom (u : Seq) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f,hf,lf,ef⟩ := hp
    obtain ⟨g,hg,lg,eg⟩ := hq
    refine ⟨fun n x => f n x + g n x, fun n => (hf n).add (hg n), ?_, ?_⟩
    · intro y; rw [map_add]; exact (lf y).add (lg y)
    · intro u; rw [map_add, ← ef u, ← eg u]; rfl
  | monomial d a =>
    obtain ⟨v,hv⟩ := representative (m.hom a)
    have hlim := m.lim a
    rw [← hv, Germ.coe_tendsto] at hlim
    refine ⟨fun n x => v n * x ^ d, fun _ => continuous_const.mul (continuous_id.pow _), ?_, ?_⟩
    · intro y; rw [aeval_monomial]; exact hlim.mul tendsto_const_nhds
    · intro u
      change _ = eval₂ m.hom (u : Seq) _
      rw [eval₂_monomial, ← hv]
      rfl

/-- A simple real root of a polynomial over the original field lifts to a
root over the perturbed field, with the correct limiting value. -/
theorem lift_root (m : Motion K) {x : ℝ} {p : K[X]} (hx : aeval x p = 0)
    (hd : aeval x (derivative p) ≠ 0) :
    ∃ z : Seq, z.Tendsto (𝓝 x) ∧ eval₂RingHom m.hom z p = 0 := by
  obtain ⟨f,hc,hl,he⟩ := polynomial_functions m p
  let q := p.map (algebraMap K ℝ)
  have hq : q.eval x = 0 := (eval_map_algebraMap ..).trans hx
  have hdq : (derivative q).eval x ≠ 0 := by
    rwa [show q = _ from rfl, derivative_map, eval_map_algebraMap]
  obtain ⟨u,hu,hu'⟩ := select_root hq hdq hc (fun y => by
    rw [show q = _ from rfl, eval_map_algebraMap]; exact hl y)
  exact ⟨u,hu.germ_tendsto,(he u).symm.trans (Germ.coe_eq.mpr hu')⟩

end Sharp.IID.Perturb
