module

public import ProphetSecretary.Proofs.Windows.Grid
public import ProphetSecretary.Proofs.Windows.LogWeight

/-! Integrating the single-label estimate in win.tex:926–953.
The endpoint of the varying cut is Lipschitz. At the full score its
profile agrees with the original individual window. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Sum
open Variation Percentile
variable {n : ℕ} {A : System n} {a : Test} {D : Bool} {q : ℝ} {i : Fin n}
  {f : ℝ → Cut} {ρ G Y : Fn} {M t : ℝ}

def full (A : System n) (p : Weights) (i : Fin n) :=
  ∫ x in (0:ℝ)..1, A.ρ i x * p.H (prim (single A i) x)

def rank (A : System n) (a : Test) (i : Fin n) :=
  ∫ t in (0:ℝ)..1, Grid.J a t (A.ρ i t)

private theorem endpoint (s : FamilyState ρ G f) (d : Data ρ G M) (hρ : IsTail ρ) :
    ContinuousOn (fun t => (f t).Y t) unit := by
  have hh : Bound (fun t => (f t).Y t) 0 1 (1 + M*Variation.C M) := by
    intro x hx y hy hxy
    have hu := s.Y_dist d hρ hy ⟨hx.1,hxy⟩ (right_mem_Icc.mpr hx.1)
    have hv := (s.state y hy).bound x ⟨hx.1,hxy⟩ y (right_mem_Icc.mpr hy.1) hxy
    refine (abs_sub_le _ ((f y).Y x) _).trans ?_
    rw [abs_sub_comm ((f y).Y x)]
    exact (add_le_add hv hu).trans_eq (by ring)
  exact (hh.lip (add_nonneg zero_le_one (mul_nonneg d.pos.le (Cpos _).le))).continuousOn

private theorem actual (ha : A.base) (p : Weights)
    (s : FamilyState (A.ρ i) A.F f) (d : Data (A.ρ i) A.F M) :
    contribution p (A.ρ i) f 1 = full A p i := by
  let v : Cut := ⟨prim (single A i),single A i⟩
  have h₁ : (1:ℝ) ∈ unit := ⟨zero_le_one,le_rfl⟩
  have hs : State (A.ρ i) A.F 1 0 v := by
    refine ⟨single_slope ha i h₁,fun _ _ => rfl,?_⟩
    intro x hx
    change single A i x = step (A.ρ i) A.F 1 0 (single A i) x
    rw [step,single_hazard ha i hx,neg_zero,zero_sub,neg_neg,
      exp_log (show 0 < single A i x from Profile.Bpos ha i (Profile.len_ge ha i hx))]
  have he := (s.unique d (is_tail ha i) h₁ (hs.solves d)).1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro x hx
  simp only [← he hx]
  rfl

private theorem flat (h : Grid.Input a D ρ Y q) :
    ∀ᵐ x ∂uniform, x < (if D then a.star else 0) → ρ x = 1 := by
  filter_upwards [h.cap.2.2,ae_open] with x hx hx'
  cases D
  · exact fun hz => (not_lt_of_ge hx'.1.le hz).elim
  · exact hx.1 ∘ (fun hz => lt_of_lt_of_le hz
      (h.valid.2.2.2.2.1.2.trans h.hq.1))

private theorem constant_cut (h : Grid.Input a D ρ Y q)
    (s : FamilyState ρ G f) (d : Data ρ G M)
    (ht : t ∈ unit) (he : t = if D then a.star else 0) :
    (f t).solves (fun _ => 1) G t ∧
    contribution a.p ρ f t = ∫ x in (0:ℝ)..t, a.p.H ((f t).Y x) := by
  have hr {b : ℝ} (hb : b ∈ Icc 0 t) :
      ∀ᵐ x ∂volume.restrict (Ioc b t), ρ x = 1 := by
    have hu : Ioc b t ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc hb.1 ht.2
    have hm : ∀ᵐ x ∂volume.restrict (Ioc b t), x ≠ t := by
      exact ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [ae_mono (Measure.restrict_mono hu le_rfl) (flat h),
      ae_restrict_mem measurableSet_Ioc,hm] with x hx hx' hn
    exact hx (he ▸ hx'.2.lt_of_ne hn)
  have st := s.state t ht
  have hu := st.solves d
  constructor
  · refine ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1,?_,?_⟩
    · exact (continuousOn_const.mul (d.cont.comp st.cont st.maps)).integrableOn_Icc
    intro x hx
    rw [hu.2.2.2.2.2 _ hx]
    congr 2
    rw [intervalIntegral.integral_of_le hx.2,intervalIntegral.integral_of_le hx.2]
    exact integral_congr_ae ((hr hx).mono fun _ hz => by simp only [hz])
  · rw [contribution,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae ((hr (left_mem_Icc.mpr ht.1)).mono fun _ hz => by simp only [hz,one_mul])

private theorem integrated (h : Grid.Input a D ρ Y q)
    (ht : t ∈ unit) (he : t = if D then a.star else 0)
    (hac : AbsolutelyContinuousOnInterval (contribution a.p ρ f) 0 1)
    (hder : ∀ᵐ x ∂uniform, deriv (contribution a.p ρ f) x ≤
      contributionBound a.p ρ x (Y x)) :
    contribution a.p ρ f 1 - contribution a.p ρ f t -
      (∫ x in (0:ℝ)..1, Grid.J a x (ρ x)) ≤ residual a.p ρ Y t := by
  let c := contribution a.p ρ f
  have hc : AbsolutelyContinuousOnInterval c t 1 := hac.mono (by
    rw [uIcc_of_le ht.2,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ht.1 le_rfl)
  have hi : Integrable (deriv c) uniform := hac.intervalIntegrable_deriv.1
  have hno : ∀ᵐ x ∂uniform, x ≠ t := ae_restrict_of_ae (by simp [ae_iff])
  have hr : residual a.p ρ Y t = ∫ x, Grid.cost a D ρ Y x ∂uniform := by
    rw [he,Key.uniform_interval]
    rfl
  change c 1 - c t - _ ≤ _
  rw [← hc.integral_deriv_eq_sub,← Key.upper_slice _ ht,← Key.uniform_interval,hr,
    ← integral_sub (hi.indicator measurableSet_Ioi) h.J_reg.int.1]
  refine integral_mono_ae ((hi.indicator measurableSet_Ioi).sub h.J_reg.int.1) h.cost_int.1 ?_
  filter_upwards [hno,hder,flat h,ae_open] with x hn hd hx hx'
  unfold Grid.cost Grid.J
  refine sub_le_sub ?_ le_rfl
  rcases hn.lt_or_gt with hearly|hlate
  · have hρ := hx (he ▸ hearly)
    have hv : (∫ z in (0:ℝ)..x, a.p.ω z*(ρ z-ρ x)) = 0 := by
      refine Eq.trans (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_) (by simp)
      intro z hz
      dsimp only
      rw [uIcc_of_le hx'.1.le] at hz
      have hz' : z ∈ unit := ⟨hz.1,hz.2.trans hx'.2.le⟩
      have heq : ρ z = ρ x := le_antisymm ((h.prob hz').2.trans_eq hρ.symm)
        (h.anti hz' (Ioo_subset_Icc_self hx') hz.2)
      rw [heq,sub_self,mul_zero]
    rw [indicator_of_notMem (show x ∉ Ioi t from hearly.not_gt),← he,
      ind,ite_eq_left hearly,contributionBound,hv,mul_zero,sub_zero,one_mul,sub_self]
  · rw [indicator_of_mem (show x ∈ Ioi t from hlate),← he,ind,
      ite_eq_right hlate.not_gt,zero_mul,zero_mul,sub_zero]
    exact hd

theorem label (ha : A.base) (hav : a.valid) (hg : a.g = A.g)
    (hc : a.covers q A.F) (hcap : caps D q a.β (A.ρ i)) :
    let r := if D then a.star else 0
    ∃ (Y : Fn) (u : Cut), Grid.Input a D (A.ρ i) Y q ∧
      u.solves (fun _ => 1) A.F r ∧
      full A a.p i - rank A a i ≤
        (∫ x in (0:ℝ)..r, a.p.H (u.Y x)) + residual a.p (A.ρ i) Y r := by
  let r := if D then a.star else 0
  have v : Grid.Valid a := ⟨hav⟩
  have hp := v.hp
  have hb := hc.2.1
  rw [hg] at hp hb
  have hr : r ∈ unit := by
    unfold r
    split
    · exact ⟨hav.2.2.2.2.1.1,hav.2.2.2.2.1.2.trans
        (v.hq₀.2.trans hav.2.2.2.2.2.2.1)⟩
    · exact ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ unit := ⟨zero_le_one,le_rfl⟩
  have e : a.p.interp A.F 1 = A.F := by
    ext x
    simp [Weights.interp]
  have d := interp_data ha i hp hb h₁
  rw [e] at d
  obtain ⟨f,s⟩ := d.family
  have hsol (t) (ht : t ∈ unit) : (f t).solves (A.ρ i) (a.p.interp A.F 1) t := by
    rw [e]
    exact (s.state t ht).solves d
  obtain ⟨hf,hd⟩ := Single.single A ha i hp hb 1 h₁ hsol
  have hρ := is_tail ha i
  let Y := Grid.ext (fun t => (f t).Y t)
  have he (t : ℝ) (ht : t ∈ unit) : Y t = (f t).Y t := Grid.ext_eq ht _
  have input : Grid.Input a D (A.ρ i) Y q := by
    refine ⟨v,hc.1,hcap,(Grid.ext_cont (endpoint s d hρ)).measurable,?_⟩
    intro t ht
    rw [he _ ht,hg]
    exact hf t ht
  obtain ⟨hs,heq⟩ := constant_cut input s d hr rfl
  have hh : ∀ᵐ x ∂uniform, deriv (contribution a.p (A.ρ i) f) x ≤
      contributionBound a.p (A.ρ i) x (Y x) := by
    filter_upwards [hd,ae_open] with x hx hx'
    rwa [he _ (Ioo_subset_Icc_self hx')]
  have h := integrated input hr rfl (s.cost_AC d hρ hp) hh
  rw [actual ha _ s d,heq] at h
  refine ⟨Y,f r,input,hs,?_⟩
  change full A a.p i - rank A a i ≤ (∫ x in (0:ℝ)..r, a.p.H ((f r).Y x)) +
    residual a.p (A.ρ i) Y r
  rw [← sub_le_iff_le_add', sub_right_comm]
  exact h

end Sharp.Windows.Sum
