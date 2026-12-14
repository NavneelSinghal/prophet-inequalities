module

public import ProphetSecretary.Proofs.IID.AlgebraicRoot

/-!
Extending a perturbation from K to K(x). Represent each element as p(x)/q(x)
with q(x) nonzero. Its perturbed denominator is eventually nonzero. Equality
of two representations reduces to a polynomial relation by cross multiplication.
-/

@[expose] public section
noncomputable section

namespace Sharp.IID.Perturb
open Polynomial Filter Set
open scoped Topology IntermediateField

private lemma plus {f g : Seq} {x y : ℝ} (hf : f.Tendsto (𝓝 x)) (hg : g.Tendsto (𝓝 y)) :
    (f + g).Tendsto (𝓝 (x+y)) := by
  obtain ⟨f,rfl⟩ := representative f
  obtain ⟨g,rfl⟩ := representative g
  exact ((Germ.coe_tendsto.mp hf).add (Germ.coe_tendsto.mp hg)).germ_tendsto

private lemma monomial_lim {f g : Seq} {x y : ℝ} (hf : f.Tendsto (𝓝 x))
    (hg : g.Tendsto (𝓝 y)) (d : ℕ) : (f * g ^ d).Tendsto (𝓝 (x * y^d)) := by
  obtain ⟨f,rfl⟩ := representative f
  obtain ⟨g,rfl⟩ := representative g
  exact ((Germ.coe_tendsto.mp hf).mul ((Germ.coe_tendsto.mp hg).pow d)).germ_tendsto

private lemma quotient {f g : Seq} {x y : ℝ} (hf : f.Tendsto (𝓝 x))
    (hg : g.Tendsto (𝓝 y)) (hy : y ≠ 0) :
    (f/g).Tendsto (𝓝 (x/y)) ∧ f = f/g * g := by
  obtain ⟨f,rfl⟩ := representative f
  obtain ⟨g,rfl⟩ := representative g
  refine ⟨((Germ.coe_tendsto.mp hf).div (Germ.coe_tendsto.mp hg) hy).germ_tendsto, ?_⟩
  rw [← Germ.coe_div, ← Germ.coe_mul, Germ.coe_eq]
  exact ((Germ.coe_tendsto.mp hg).eventually_ne hy).mono fun n hn =>
    (div_mul_cancel₀ (f n) hn).symm

private lemma cancel {g : Seq} {y : ℝ} (hg : g.Tendsto (𝓝 y)) (hy : y ≠ 0)
    {f h : Seq} (e : f * g = h * g) : f = h := by
  obtain ⟨f,rfl⟩ := representative f
  obtain ⟨g,rfl⟩ := representative g
  obtain ⟨h,rfl⟩ := representative h
  rw [← Germ.coe_mul, ← Germ.coe_mul, Germ.coe_eq] at e
  apply Germ.coe_eq.mpr
  filter_upwards [e,(Germ.coe_tendsto.mp hg).eventually_ne hy] with n he hn
  exact mul_right_cancel₀ hn he

variable {K : Type} [Field K] [Algebra K ℝ] {x : ℝ} {z : Seq}

/-- The two evaluations agree in the limit, and the second kills every
polynomial killed by the first. -/
structure Lift (m : Motion K) (x : ℝ) (z : Seq) : Prop where
  lim : z.Tendsto (𝓝 x)
  ker : ∀ p : K[X], aeval x p = 0 → eval₂RingHom m.hom z p = 0

variable {m : Motion K}

private lemma poly_lim (h : Lift m x z) (p : K[X]) :
    (eval₂RingHom m.hom z p).Tendsto (𝓝 (aeval x p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add]; exact plus hp hq
  | monomial d a =>
    change (eval₂ m.hom z _).Tendsto _
    rw [eval₂_monomial, aeval_monomial]
    exact monomial_lim (m.lim a) h.lim d

private def Rel (m : Motion K) (x : ℝ) (z : Seq) (r : ℝ) (w : Seq) : Prop :=
  ∃ p q : K[X], aeval x q ≠ 0 ∧ aeval x p = r * aeval x q ∧
    eval₂RingHom m.hom z p = w * eval₂RingHom m.hom z q

private lemma unique (h : Lift m x z) {r : ℝ} {w w' : Seq}
    (hw : Rel m x z r w) (hw' : Rel m x z r w') : w = w' := by
  obtain ⟨p,q,hq,ep,ew⟩ := hw
  obtain ⟨p',q',hq',ep',ew'⟩ := hw'
  have he := h.ker (p*q'-p'*q) (by rw [map_sub,map_mul,map_mul,ep,ep']; ring)
  rw [map_sub,map_mul,map_mul,ew,ew',sub_eq_zero] at he
  apply cancel (poly_lim h q) hq
  apply cancel (poly_lim h q') hq'
  rw [he]
  ring

private lemma rel_exists (h : Lift m x z) (r : K⟮x⟯) :
    ∃ w, Rel m x z (r : ℝ) w ∧ w.Tendsto (𝓝 (r : ℝ)) := by
  obtain ⟨p,q,he⟩ := (IntermediateField.mem_adjoin_simple_iff K _).mp r.2
  by_cases hq : aeval x q = 0
  · have hr : (r : ℝ) = 0 := by rw [he,hq,div_zero]
    rw [hr]
    exact ⟨0,⟨0,1,by simp,by simp,by simp⟩,
      (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ))).germ_tendsto⟩
  · obtain ⟨hl,hw⟩ := quotient (poly_lim h p) (poly_lim h q) hq
    rw [← he] at hl
    exact ⟨_,⟨p,q,hq,by rw [he, div_mul_cancel₀ _ hq],hw⟩,hl⟩

private lemma rel_add {r s : ℝ} {w v : Seq} (hr : Rel m x z r w) (hs : Rel m x z s v) :
    Rel m x z (r+s) (w+v) := by
  obtain ⟨p,q,hq,ep,ew⟩ := hr
  obtain ⟨p',q',hq',ep',ew'⟩ := hs
  refine ⟨p*q'+p'*q, q*q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_, ?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,ep,ep']; ring
  · rw [map_add,map_mul,map_mul,map_mul,ew,ew']; ring

private lemma rel_mul {r s : ℝ} {w v : Seq} (hr : Rel m x z r w) (hs : Rel m x z s v) :
    Rel m x z (r*s) (w*v) := by
  obtain ⟨p,q,hq,ep,ew⟩ := hr
  obtain ⟨p',q',hq',ep',ew'⟩ := hs
  refine ⟨p*p', q*q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_, ?_⟩
  · rw [map_mul,map_mul,ep,ep']; ring
  · rw [map_mul,map_mul,ew,ew']; ring

/-- Extend across one real generator. -/
theorem extend (h : Lift m x z) :
    ∃ n : Motion K⟮x⟯,
      (∀ a : K, n.hom (algebraMap K K⟮x⟯ a) = m.hom a) ∧
      n.hom ⟨x,IntermediateField.mem_adjoin_simple_self K x⟩ = z := by
  choose f hf hl using rel_exists h
  let g : K⟮x⟯ →+* Seq := {
    toFun := f
    map_one' := unique h (hf 1) ⟨1,1,by simp,by simp,by simp⟩
    map_mul' := fun a b => unique h (hf (a*b)) (rel_mul (hf a) (hf b))
    map_zero' := unique h (hf 0) ⟨0,1,by simp,by simp,by simp⟩
    map_add' := fun a b => unique h (hf (a+b)) (rel_add (hf a) (hf b)) }
  refine ⟨⟨g,hl⟩, fun a => unique h (hf _) ?_, unique h (hf _) ?_⟩
  · refine ⟨Polynomial.C a,1,by simp,?_,?_⟩
    · rw [aeval_C,map_one,mul_one]; rfl
    · rw [map_one,mul_one]; exact eval₂_C ..
  · refine ⟨X,1,by simp,by simp,?_⟩
    rw [map_one,mul_one]
    exact eval₂_X ..

/-- For a transcendental generator there are no relations to check. -/
theorem lift_transcendental (m : Motion K) (hx : Transcendental K x)
    (hz : z.Tendsto (𝓝 x)) : Lift m x z :=
  ⟨hz, fun p hp => by rw [transcendental_iff.mp hx p hp, map_zero]⟩

/-- For an algebraic generator it is enough to lift its minimal polynomial.
In characteristic zero the latter has simple roots. -/
theorem lift_generator [CharZero K] (m : Motion K) (x : ℝ) : ∃ z, Lift m x z := by
  by_cases hx : IsAlgebraic K x
  · have hs := (minpoly.irreducible hx.isIntegral).separable
    have hm := minpoly.aeval K x
    obtain ⟨z,hz,he⟩ := lift_root m hm (hs.aeval_derivative_ne_zero hm)
    refine ⟨z,hz,fun p hp => ?_⟩
    obtain ⟨q,rfl⟩ := minpoly.dvd K x hp
    rw [map_mul,he,zero_mul]
  · exact ⟨_,lift_transcendental m hx
      (tendsto_const_nhds (x := x) (f := (atTop : Filter ℕ))).germ_tendsto⟩

end Sharp.IID.Perturb
