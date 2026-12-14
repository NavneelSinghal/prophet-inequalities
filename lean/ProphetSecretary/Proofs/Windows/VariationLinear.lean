module

public import ProphetSecretary.Proofs.Windows.VariationLower

/-! Lipschitz estimates for the coefficients of the variational equation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Variation
open Percentile

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

def Bound (w : Fn) (a b K : ℝ) :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |w y - w x| ≤ K * (y-x)

lemma Bound.lip (h : Bound w a b M) (hM : 0 ≤ M) :
    LipschitzOnWith ⟨M,hM⟩ w (Icc a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total x y with hxy|hyx
  · rw [dist_comm, dist_comm x, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h x hx y hy hxy
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h y hy x hx hyx

lemma Bound.join {r s : ℝ} (h : Bound w a c r) (k : Bound w c b s) :
    Bound w a b (max r s) := by
  intro x hx y hy hxy
  rcases le_total y c with hyc|hcy
  · exact (h x ⟨hx.1,hxy.trans hyc⟩ y ⟨hy.1,hyc⟩ hxy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hxy))
  rcases le_total c x with hcx|hxc
  · exact (k x ⟨hcx,hx.2⟩ y ⟨hcy,hy.2⟩ hxy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hxy))
  refine (abs_sub_le _ (w c) _).trans ?_
  have h₁ := (h x ⟨hx.1,hxc⟩ c ⟨hx.1.trans hxc, le_rfl⟩ hxc).trans
    (mul_le_mul_of_nonneg_right (le_max_left r s) (sub_nonneg.mpr hxc))
  have h₂ := (k c ⟨le_rfl,hcy.trans hy.2⟩ y ⟨hcy,hy.2⟩ hcy).trans
    (mul_le_mul_of_nonneg_right (le_max_right r s) (sub_nonneg.mpr hcy))
  linarith

def blend (u x y : ℝ) := (1-u)*x+u*y

lemma blend_unit (hu : x ∈ unit) (ha : a ∈ unit) (hb : b ∈ unit) : blend x a b ∈ unit :=
  convex_Icc (0:ℝ) 1 ha hb (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel _ _)

lemma open_affine (h : ContinuousOn w unit) (ha : a ∈ unit) (hb : b ∈ unit)
    (hab : a < b)
    (hf : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y → ∀ u ∈ unit,
      w (blend u x y) = blend u (w x) (w y)) (u) (hu : u ∈ unit) :
    w (blend u a b) = blend u (w a) (w b) := by
  have sub : Icc a b ⊆ unit := Icc_subset_Icc ha.1 hb.2
  have left (y) (hy : y ∈ Ioo a b) : w (blend u a y) = blend u (w a) (w y) := by
    have H : EqOn (fun x => w (blend u x y)) (fun x => blend u (w x) (w y)) (Ioo a y) :=
      fun x hx => hf x ⟨hx.1, hx.2.trans hy.2⟩ y hy hx.2 u hu
    have si : Icc a y ⊆ unit := (Icc_subset_Icc le_rfl hy.2.le).trans sub
    apply H.of_subset_closure (t := Icc a y) _ _ Ioo_subset_Icc_self
      (by rw [closure_Ioo hy.1.ne]) (left_mem_Icc.mpr hy.1.le)
    · apply h.comp (f := fun x => blend u x y)
      · unfold blend
        fun_prop
      · exact fun x hx => blend_unit hu (si hx) (sub (Ioo_subset_Icc_self hy))
    · exact (continuousOn_const.mul (h.mono si)).add continuousOn_const
  have H : EqOn (fun y => w (blend u a y)) (fun y => blend u (w a) (w y)) (Ioo a b) :=
    fun y hy => left y hy
  apply H.of_subset_closure (t := Icc a b) _ _ Ioo_subset_Icc_self
      (by rw [closure_Ioo hab.ne]) (right_mem_Icc.mpr hab.le)
  · apply h.comp (f := fun y => blend u a y)
    · unfold blend
      fun_prop
    · exact fun y hy => blend_unit hu ha (sub hy)
  · exact continuousOn_const.add (continuousOn_const.mul (h.mono sub))

lemma piece_bound (h : ContinuousOn w unit) (ha : a ∈ unit) (hb : b ∈ unit)
    (hab : a < b) (D : Finset ℝ)
    (hf : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y → (∀ d ∈ D, d ∉ Icc x y) →
      ∀ u ∈ unit, w (blend u x y) = blend u (w x) (w y)) :
    ∃ K, 0 ≤ K ∧ Bound w a b K := by
  induction D using Finset.strongInductionOn generalizing a b with
  | _ D ih =>
    by_cases H : ∃ c ∈ D, c ∈ Ioo a b
    · obtain ⟨c,hc,hc'⟩ := H
      have hcu : c ∈ unit := ⟨ha.1.trans hc'.1.le,hc'.2.le.trans hb.2⟩
      have H' := Finset.erase_ssubset hc
      obtain ⟨r,hr,l⟩ := ih _ H' ha hcu hc'.1 (by
        intro x hx y hy hxy hs
        refine hf x ⟨hx.1,hx.2.trans hc'.2⟩ y ⟨hy.1,hy.2.trans hc'.2⟩ hxy ?_
        intro z hz hmem
        exact hs z (Finset.mem_erase.mpr ⟨(hmem.2.trans_lt hy.2).ne,hz⟩) hmem)
      obtain ⟨s,hs,k⟩ := ih _ H' hcu hb hc'.2 (by
        intro x hx y hy hxy hs
        refine hf x ⟨hc'.1.trans hx.1,hx.2⟩ y ⟨hc'.1.trans hy.1,hy.2⟩ hxy ?_
        intro z hz hmem
        exact hs z (Finset.mem_erase.mpr ⟨(hx.1.trans_le hmem.1).ne',hz⟩) hmem)
      exact ⟨max r s, hr.trans (le_max_left _ _), l.join k⟩
    · have hlin := open_affine h ha hb hab (fun x hx y hy hxy => hf x hx y hy hxy
        (fun z hz hmem => H ⟨z,hz,hx.1.trans_le hmem.1,hmem.2.trans_lt hy.2⟩))
      let K := (w b - w a)/(b-a)
      have eq (z) (hz : z ∈ Icc a b) : w z = w a + K*(z-a) := by
        have hba := sub_pos.mpr hab
        have hzu : (z-a)/(b-a) ∈ unit :=
          ⟨div_nonneg (sub_nonneg.mpr hz.1) hba.le,
            (div_le_one hba).mpr (sub_le_sub_right hz.2 _)⟩
        have he := hlin _ hzu
        rw [show blend ((z-a)/(b-a)) a b = z by unfold blend; field_simp; ring] at he
        rw [he]
        unfold blend K
        ring
      refine ⟨|K|, abs_nonneg _, ?_⟩
      intro x hx y hy hxy
      rw [eq x hx, eq y hy, show w a + K*(y-a) - (w a + K*(x-a)) = K*(y-x) by ring,
        abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]

lemma linear_lip (h : linear w) : ∃ K, LipschitzOnWith K w unit := by
  obtain ⟨hc,D,hd⟩ := h
  obtain ⟨K,hK,b⟩ := piece_bound hc ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_lt_one D
    (fun x hx y hy => hd x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy))
  exact ⟨_,b.lip hK⟩


open Profile Length
variable {n : ℕ} {A : System n} (ha : A.base) {p : Weights}

include ha

lemma prod_inc (s : Finset (Fin n)) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∏ i ∈ s, A.B i y) - (∏ i ∈ s, A.B i x) ≤ s.card * (y-x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hy := hx.trans hxy
    have hu : (∏ j ∈ s, A.B j y) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => (Bpos ha j hy).le) (fun j _ => B_le_one _ _ _)
    have hb := ((regular ha).bound.B_lipschitz i).dist_le_mul y x
    rw [Real.dist_eq, NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg
      (sub_nonneg.mpr hxy)] at hb
    have h₁ := (mul_le_of_le_one_left (sub_nonneg.mpr ((regular ha).bound.B_mono i hxy))
      hu).trans ((le_abs_self _).trans hb)
    have h₂ := (mul_le_mul_of_nonneg_left ih (Bpos ha i hx).le).trans (mul_le_of_le_one_left
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hxy)) (B_le_one _ _ _))
    linarith

lemma F_lipschitz : ∃ K, LipschitzOnWith K A.F unit := by
  have hg := ha.2.2.1
  have hl := sub_pos.mpr hg.2
  let K := A.g * (n * cap A.g) / ((1-A.g)*(1-A.g))
  have hk : 0 ≤ K := div_nonneg (mul_nonneg hg.1.le
    (mul_nonneg (Nat.cast_nonneg _) (cap_nonneg hg))) (mul_self_nonneg _)
  have bd : Bound A.F 0 1 K := by
    intro x hx y hy hxy
    have htx := time_nonneg ha hx
    have hty := time_nonneg ha hy
    have hxy' := time_mono ha hx hy hxy
    have ht : A.time y - A.time x ≤ cap A.g * (y-x) := by
      have h := clock_lower ha htx hxy'
      rw [(time_spec ha hx).2, (time_spec ha hy).2, ← mul_sub] at h
      rwa [cap, div_mul_eq_mul_div, le_div_iff₀ hl]
    have hs := prod_inc ha Finset.univ htx hxy'
    rw [Finset.card_univ, Fintype.card_fin] at hs
    have hb : A.S (A.time y) - A.S (A.time x) ≤ n * cap A.g * (y-x) := by
      rw [mul_assoc]
      exact hs.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    have hmon := S_mono ha htx hty hxy'
    have hbx := Spos ha htx
    have hby := Spos ha hty
    unfold System.F
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (div_le_div_of_nonneg_left hg.1.le hbx hmon)),
      div_sub_div _ _ hbx.ne' hby.ne', mul_comm _ A.g, ← mul_sub]
    unfold K
    rw [div_mul_eq_mul_div, mul_assoc A.g]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hg.1.le)
      (mul_pos hbx hby).le).trans (div_le_div_of_nonneg_left
        (mul_nonneg hg.1.le (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cap_nonneg hg))
          (sub_nonneg.mpr hxy))) (mul_pos hl hl) (mul_le_mul (S_bounds ha htx).1
            (S_bounds ha hty).1 hl.le hbx.le))
  exact ⟨_,bd.lip hk⟩

lemma interp_lipschitz (hp : p.valid A.g) (θ : ℝ) :
    ∃ K, LipschitzOnWith K (p.interp A.F θ) unit := by
  obtain ⟨k,hk⟩ := F_lipschitz ha
  obtain ⟨l,hl⟩ := linear_lip hp.1
  have ht : LipschitzWith ⟨|θ|,abs_nonneg _⟩ (fun x : ℝ => θ*x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    exact le_rfl
  exact ⟨_,hl.add (ht.comp_lipschitzOnWith (hk.sub hl))⟩

end Sharp.Windows.Variation
