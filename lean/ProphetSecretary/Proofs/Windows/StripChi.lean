module

public import ProphetSecretary.Proofs.Windows.StripChiBelow
public import ProphetSecretary.Proofs.Windows.StripStar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Real
namespace Sharp.Windows.StripDP.Chi
open Single

variable {a : Test} {g Y v lo hi l r c x y : ℝ} {G F f H : Fn}

variable {D j₁ j₂ : ℝ}

/-- The two sums in verify.cpp use precisely these four moments. The gaps
allow for rounding the first estimate down and the second estimate up on
the left, and for rounding them the opposite way on the right. -/
def cell (a : Test) (f H : Fn) (lo hi c D v : ℝ) : Prop :=
  ∃ l r j₁ j₂ : ℝ, 0 ≤ l ∧ l ≤ v ∧ v ≤ r ∧ r ≤ lo ∧
    j₁ ≤ (moments f H 0 l).gap (H lo) ∧
    j₂ ≤ (moments f H 0 l).cross (moments f H r lo) ∧
    a.p.χ v ≤ c * max 0 ((j₁+a.p.L hi*j₂)/D)

/-- All inputs are independent of the profile interpolating L and F. -/
structure Checks (a : Test) (lo hi c D : ℝ) (f H : Fn) : Prop where
  scale : 0 ≤ c
  denom : 1+a.p.U lo*mass a.p.U 1 hi ≤ D
  below : Below a a.p.L lo lo c f H
  cells : ∀ᵐ v ∂uniform, a.p.χ v ≤ 0 ∨ cell a f H lo hi c D v

theorem denom_le (ha : a.p.valid g) (hb : a.p.between g G) (hp : Positive G 1 Y)
    (hl : Positive a.p.L 1 lo) (hu : Positive a.p.U 1 hi) (hy : Y ∈ Icc lo hi) :
    den G 1 Y ≤ 1+a.p.U lo*mass a.p.U 1 hi := by
  have hh := (Star.g_bounds ha hb hp.hy hl.hy hu.hy hy.1 hy.2).2
  have hm : 0 ≤ mass G 1 Y :=
    intervalIntegral.integral_nonneg hp.hy.1 fun _ _ => one_div_nonneg.mpr (sq_nonneg _)
  have he : mass G 1 Y ≤ mass a.p.U 1 hi := by
    refine (intervalIntegral.integral_mono_on hp.hy.1
      (hp.dens_cont.intervalIntegrable_of_Icc hp.hy.1)
      ((hu.dens_cont.mono (Icc_subset_Icc le_rfl hy.2)).intervalIntegrable_of_Icc hp.hy.1)
      (fun _ hz => Star.dens_le hp hu (fun t ht => (hb t ht).2.2) hy.2 hz)).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl hp.hy.1 hy.2
      (ae_of_all _ fun _ => one_div_nonneg.mpr (sq_nonneg _))
      (hu.dens_cont.intervalIntegrable_of_Icc hu.hy.1)
  unfold den
  rw [one_mul]
  exact add_le_add_right (mul_le_mul hh he hm (hu.pos _ hl.hy).le) _

theorem bound (ha : a.p.valid g) (hb : a.p.between g G) (hp : Positive G 1 Y)
    (hl : Positive a.p.L 1 lo) (hu : Positive a.p.U 1 hi) (hy : Y ∈ Icc lo hi)
    (hc : 0 ≤ c) (hD : 1+a.p.U lo*mass a.p.U 1 hi ≤ D)
    (hf : Below a a.p.L lo lo c f H) (hcell : cell a f H lo hi c D v) :
    a.p.χ v ≤ a.kernel G Y v := by
  obtain ⟨l,r,j₁,j₂,hl₀,hlv,hvr,hr,h₁,h₂,hχ⟩ := hcell
  have hv : v ∈ Icc 0 Y := ⟨hl₀.trans hlv,hvr.trans (hr.trans hy.1)⟩
  have hf' : Below a G Y lo c f H := by
    refine ⟨hf.integrable,?_,hf.cont,hf.scale⟩
    filter_upwards [hf.density,ae_restrict_mem measurableSet_Icc] with z hz hz'
    exact ⟨hz.1,hz.2.trans (Star.dens_le hl hp (fun t ht => (hb t ht).2.1) hy.1 hz')⟩
  have hd := (denom_le ha hb hp hl hu hy).trans hD
  have hd' := hp.den_pos.trans_le hd
  have hn := nonneg ha hp hv.1
  refine hχ.trans ?_
  rw [mul_max_of_nonneg _ _ hc,mul_zero]
  refine max_le hn ?_
  rw [← mul_div_assoc,div_le_iff₀ hd']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd hn)
  rw [identity ha hp hv,mul_add,mul_left_comm c (a.p.L hi)]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left h₁ hc).trans
      (hf'.left_gap ha hp hl₀ hlv (hvr.trans hr) le_rfl hy.1 le_rfl)
  · have hh := (Star.g_bounds ha hb hp.hy hl.hy hu.hy hy.1 hy.2).1
    have H₂ := (mul_le_mul_of_nonneg_left h₂ hc).trans
      (hf'.cross ha hp hl₀ hlv hvr hr hy.1)
    exact (mul_le_mul_of_nonneg_left H₂ (hl.pos _ hu.hy).le).trans
      (mul_le_mul_of_nonneg_right hh (good_cross ha hp hv))

theorem Checks.kernel (h : Checks a lo hi c D f H)
    (ha : a.p.valid g) (hb : a.p.between g G) (hp : Positive G 1 Y)
    (hy : Y ∈ Icc lo hi) (hl : Positive a.p.L 1 lo) (hu : Positive a.p.U 1 hi) :
    ∀ᵐ v ∂uniform, a.p.χ v ≤ a.kernel G Y v := by
  filter_upwards [h.cells,show ∀ᵐ v ∂uniform, v ∈ Ioc (0:ℝ) 1 from
    ae_restrict_mem measurableSet_Ioc] with v hχ hv
  rcases hχ with hn|hc
  · exact hn.trans (nonneg ha hp hv.1.le)
  · exact bound ha hb hp hl hu hy h.scale h.denom h.below hc

variable {n : ℕ} {A : System n} {q : ℝ}

theorem Checks.covers (h : Checks a lo hi c D f H)
    (ha : A.base) (hp : a.p.valid A.g) (hb : a.p.between A.g A.F)
    (hg : a.g = A.g) (hq : q ∈ Icc a.q₀ a.q₁) (ht : a.star ∈ unit)
    (h₀ : lo ∈ Icc 0 hi) (h₁ : hi ∈ unit) (hz : 0 < ζ a.p.U 1 hi 0)
    (hl : Star.theta a.p.U lo ≤ a.star) (hr : a.star ≤ Star.theta a.p.L hi) :
    a.covers q A.F := by
  refine ⟨hq,hg.symm ▸ hb,?_⟩
  intro θ hθ u hu
  obtain ⟨hb',hp',hy,hL,hU⟩ := Star.bracket ha hp hb hθ ht hu h₀ h₁ hz hl hr
  exact h.kernel hp hb' hp' hy hL hU

theorem covers_zero (hb : a.p.between a.g F) (hq : q ∈ Icc a.q₀ a.q₁)
    (ht : a.star = 0) (hχ : ∀ᵐ v ∂uniform, a.p.χ v ≤ 0) :
    a.covers q F := by
  refine ⟨hq,hb,?_⟩
  intro θ _ u hu
  have hy := hu.2.2.2.1 a.star (right_mem_Icc.mpr ht.ge)
  rw [show (∫ s in (0:ℝ)..a.star, u.w s) = 0 by rw [ht,intervalIntegral.integral_same]] at hy
  filter_upwards [hχ,show ∀ᵐ v ∂uniform, v ∈ Ioc (0:ℝ) 1 from
    ae_restrict_mem measurableSet_Ioc] with v hv hv'
  simpa [Test.kernel,hy,not_le.mpr hv'.1] using hv


/-- The rescaling test on the old and new step weights implies the required
comparison of differences of their primitives. -/
theorem Below.of_weights {W : Fn} (ha : a.p.valid g) (hl : lo ∈ unit)
    (hi : IntervalIntegrable f volume 0 lo)
    (hd : ∀ᵐ z ∂volume.restrict (Icc 0 lo), f z ∈ Icc 0 (dens a.p.L 1 lo z))
    (hw : IntervalIntegrable W volume 0 lo)
    (hs : ∀ᵐ z ∂volume.restrict (Icc 0 lo), c*W z ≤ a.p.W z) :
    Below a a.p.L lo lo c f (fun y => ∫ z in (0:ℝ)..y, W z) := by
  refine ⟨hi,hd,?_,?_⟩
  · have hj : IntegrableOn W (uIcc 0 lo) volume := by
      rw [uIcc_of_le hl.1,integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hl.1).mp hw
    simpa [uIcc_of_le hl.1] using intervalIntegral.continuousOn_primitive_interval hj
  · intro x hx y hy
    have hu := Variation.W_int ha
    unfold Weights.H
    rw [intervalIntegral.integral_interval_sub_left
        (Variation.subint hw le_rfl (hx.1.trans hy.1) hy.2)
        (Variation.subint hw le_rfl hx.1 hx.2),
      intervalIntegral.integral_interval_sub_left
        (Variation.subint hu le_rfl (hx.1.trans hy.1) (hy.2.trans hl.2))
        (Variation.subint hu le_rfl hx.1 (hx.2.trans hl.2)),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_ae_restrict hy.1
      ((Variation.subint hw hx.1 hy.1 hy.2).const_mul _)
      (Variation.subint hu hx.1 hy.1 (hy.2.trans hl.2))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hx.1 hy.2) hs)

/-- Bounds for the rounded quantities al, bl, ar, br after division by M.
The left and right intervals omit the current cell. -/
theorem cell_of_round {al bl ar br h : ℝ} (hl : 0 ≤ l) (hlv : l ≤ v)
    (hvr : v ≤ r) (hr : r ≤ lo)
    (hal : al ∈ Icc 0 (moments f H 0 l).A)
    (hbl : (moments f H 0 l).B ≤ bl) (hbl₀ : 0 ≤ bl)
    (har : (moments f H r lo).A ∈ Icc 0 ar)
    (hbr : br ∈ Icc 0 (moments f H r lo).B)
    (hh : h ∈ Icc 0 (H lo))
    (hj₁ : j₁ ≤ al*h-bl) (hj₂ : j₂ ≤ al*br-bl*ar)
    (hχ : a.p.χ v ≤ c * max 0 ((j₁+a.p.L hi*j₂)/D)) :
    cell a f H lo hi c D v := by
  refine ⟨l,r,j₁,j₂,hl,hlv,hvr,hr,hj₁.trans ?_,hj₂.trans ?_,hχ⟩
  · exact sub_le_sub (mul_le_mul hal.2 hh.2 hh.1 (hal.1.trans hal.2)) hbl
  · exact sub_le_sub (mul_le_mul hal.2 hbr.2 hbr.1 (hal.1.trans hal.2))
      (mul_le_mul hbl har.2 har.1 hbl₀)

end Sharp.Windows.StripDP.Chi

