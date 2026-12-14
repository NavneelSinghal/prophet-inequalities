module

public import ProphetSecretary.Proofs.IID.AlgebraicAdjoin
public import Mathlib.Basic.Real.Sign

/-!
For the algebraicity step of finite-horizons.tex, we need one consequence of
real quantifier elimination. The projection of a finite rational polynomial sign
condition onto any coordinate contains a neighborhood of each transcendental
point in the projection. We prove that consequence directly by lifting sequences.
-/

@[expose] public section
noncomputable section

namespace Sharp.IID
open Filter Set MvPolynomial
open scoped Topology IntermediateField

namespace Perturb

/-- Starting with the specified transcendental coordinate, adjoin the
remaining coordinates one by one, extending the perturbation at each step. -/
theorem finite_extension {t : ℝ} (ht : Transcendental ℚ t) {z : Seq}
    (hz : z.Tendsto (𝓝 t)) (s : Finset ℝ) :
    ∃ (K : IntermediateField ℚ ℝ) (m : Motion K) (h : t ∈ K),
      m.hom ⟨t,h⟩ = z ∧ ∀ r ∈ s, r ∈ K := by
  induction s using Finset.induction_on with
  | empty =>
    let m : Motion ℚ :=
      ⟨(Germ.coeRingHom atTop).comp ((Pi.constRingHom ℕ ℝ).comp (algebraMap ℚ ℝ)),
        fun a => (tendsto_const_nhds (x := algebraMap ℚ ℝ a)
          (f := (atTop : Filter ℕ))).germ_tendsto⟩
    obtain ⟨n,_,he⟩ := extend (lift_transcendental m ht hz)
    exact ⟨ℚ⟮t⟯,n,_,he,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨K,m,h,he,hs⟩ := ih
    obtain ⟨w,hw⟩ := lift_generator m x
    obtain ⟨n,hn,_⟩ := extend hw
    let L := (K⟮x⟯).restrictScalars ℚ
    have hKL : K ≤ L := fun r hr => (K⟮x⟯).algebraMap_mem (⟨r,hr⟩ : K)
    refine ⟨L,n,hKL h,(hn ⟨t,h⟩).trans he,?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact IntermediateField.mem_adjoin_simple_self K _
    · exact hKL (hs _ hr)

/-- Rational polynomial evaluation commutes with any ring homomorphism
between the coefficient algebras. -/
private lemma eval_hom {A B ι : Type} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (h : A →+* B) (a : ι → A) (p : MvPolynomial ι ℚ) :
    h (aeval a p) = aeval (fun i => h (a i)) p := by
  have he : h.comp (aeval a).toRingHom =
      (aeval (R := ℚ) (fun i => h (a i))).toRingHom := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_rat ..) ?_
    intro i
    simp
  exact DFunLike.congr_fun he p

/-- A nonzero value retains its sign by convergence. At a zero, use
preservation of the exact polynomial relation instead. -/
private lemma sign_eventually {K : IntermediateField ℚ ℝ} (m : Motion K)
    (a : K) (v : ℕ → ℝ) (he : (v : Seq) = m.hom a) :
    ∀ᶠ n in atTop, Real.sign (v n) = Real.sign (a : ℝ) := by
  have hl : Tendsto v atTop (𝓝 (a : ℝ)) := Germ.coe_tendsto.mp (he ▸ m.lim a)
  rcases lt_trichotomy (a : ℝ) 0 with hn | hz | hp
  · filter_upwards [hl.eventually_lt_const hn] with n h using
      (Real.sign_of_neg h).trans (Real.sign_of_neg hn).symm
  · have ha : a = 0 := Subtype.ext hz
    rw [ha,map_zero] at he
    rw [hz]
    have h0 : v =ᶠ[atTop] (fun _ => (0:ℝ)) := Germ.coe_eq.mp he
    exact h0.mono fun _ h => congrArg Real.sign h
  · filter_upwards [hl.eventually_const_lt hp] with n h using
      (Real.sign_of_pos h).trans (Real.sign_of_pos hp).symm

theorem poly_sign {K : IntermediateField ℚ ℝ} (m : Motion K) {ι : Type}
    (a : ι → K) (v : ι → ℕ → ℝ) (he : ∀ i, (v i : Seq) = m.hom (a i))
    (p : MvPolynomial ι ℚ) :
    ∀ᶠ n in atTop, Real.sign (aeval (fun i => v i n) p) =
      Real.sign (aeval (fun i => (a i : ℝ)) p) := by
  have eq : (Germ.coeRingHom atTop).comp (aeval (R := ℚ) v).toRingHom =
      m.hom.comp (aeval (R := ℚ) a).toRingHom := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_rat ..) ?_
    intro i
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X]
    exact he i
  have hh := sign_eventually m (aeval a p) (aeval v p) (DFunLike.congr_fun eq p)
  filter_upwards [hh] with n hn
  change Real.sign (Pi.evalRingHom (fun _ : ℕ => ℝ) n (aeval v p)) =
    Real.sign (algebraMap K ℝ (aeval a p)) at hn
  rw [eval_hom,eval_hom] at hn
  exact hn

end Perturb

/-- At each transcendental projected coordinate the projection is open. -/
theorem sign_projection {ι : Type} [Fintype ι] (x : ι → ℝ) (i : ι)
    (s : Finset (MvPolynomial ι ℚ)) (ht : Transcendental ℚ (x i)) :
    ∀ᶠ t in 𝓝 (x i), ∃ y : ι → ℝ, y i = t ∧
      ∀ p ∈ s, Real.sign (aeval y p) = Real.sign (aeval x p) := by
  apply eventually_iff_seq_eventually.mpr
  intro u hu
  obtain ⟨K,m,h,he,hK⟩ := Perturb.finite_extension ht hu.germ_tendsto (Finset.univ.image x)
  let a : ι → K := fun j => ⟨x j,hK _ (Finset.mem_image_of_mem x (Finset.mem_univ _))⟩
  choose v hv using fun j => Perturb.representative (m.hom (a j))
  have hi : v i =ᶠ[atTop] u := Germ.coe_eq.mp ((hv i).trans he)
  have hp := (eventually_all_finset s).mpr fun p _ => Perturb.poly_sign m a v hv p
  filter_upwards [hi,hp] with n hn hn' using ⟨fun j => v j n,hn,hn'⟩

/-- An attained maximum specified by finitely many rational polynomial
sign tests is algebraic. -/
theorem algebraic_sign_optimum {ι : Type} [Fintype ι] (x : ι → ℝ) (i : ι)
    (s : Finset (MvPolynomial ι ℚ))
    (h : ∀ y : ι → ℝ, (∀ p ∈ s, Real.sign (aeval y p) = Real.sign (aeval x p)) → y i ≤ x i) :
    IsAlgebraic ℚ (x i) := by
  by_contra ht
  obtain ⟨t,hgt,y,he,hs⟩ := (sign_projection x i s ht).exists_gt
  exact hgt.not_ge (he.ge.trans (h y hs))

end Sharp.IID
