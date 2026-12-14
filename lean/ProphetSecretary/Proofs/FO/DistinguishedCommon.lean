module

public import ProphetSecretary.Proofs.FO.DistinguishedRectangle
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Big

/-- Two-coordinate mass transfer from free-order.tex:1292–1304. The
new pair l,r has the old sum but pushes one coordinate to an endpoint. -/
lemma move_pair {f : ℝ → ℝ} {D l r u v : ℝ} (hf : ConvexOn ℝ (Icc 0 D) f)
    (hl : 0 ≤ l) (hr : r ≤ D) (hlu : l ≤ u) (hur : u ≤ r) (hs : u+v = l+r) :
    f u + f v ≤ f l + f r := by
  obtain ⟨c,hc,he⟩ := Polygon.exists_mix hlu hur
  have hm := hlu.trans hur
  have ha := sub_nonneg.mpr hc.2
  have b := hf.2 ⟨hl,hm.trans hr⟩ ⟨hl.trans hm,hr⟩ ha hc.1 (sub_add_cancel _ _)
  have a := hf.2 ⟨hl.trans hm,hr⟩ ⟨hl,hm.trans hr⟩ ha hc.1 (sub_add_cancel _ _)
  simp only [smul_eq_mul] at a b
  unfold Polygon.mix at he
  rw [he,show v = (1-c)*r+c*l by linarith only [he,hs]]
  linarith only [a,b]

/-- Fill k coordinates to D and one to w. Inductively reserve space for
the first coordinate. If it fits in w, transfer it to the remainder.
Otherwise use one full coordinate and transfer into that one. -/
lemma pack {ι : Type} {D : ℝ} (hd : 0 ≤ D) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc 0 D) f) (hn : ∀ x ∈ Icc 0 D, 0 ≤ f x) (h0 : f 0 = 0)
    (a : ι → ℝ) (ha : ∀ i, a i ∈ Icc 0 D) (s : Finset ι)
    (k : ℕ) {w : ℝ} (hw : w ∈ Icc 0 D) (h : ∑ i ∈ s, a i ≤ k*D+w) :
    ∑ i ∈ s, f (a i) ≤ k*f D+f w := by
  induction s using Finset.induction_on generalizing k w with
  | empty =>
    rw [Finset.sum_empty]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hn D ⟨hd,le_rfl⟩)) (hn _ hw)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at h ⊢
    have hu := ha i
    rcases le_total (a i) w with hle|hle
    · have h' := ih k (w := w-a i) ⟨sub_nonneg.mpr hle, (sub_le_self _ hu.1).trans hw.2⟩
        (by linarith only [h])
      have b := move_pair hf le_rfl hw.2 hu.1 hle (v := w-a i) (by ring)
      linarith only [b,h',h0]
    by_cases eq : a i = w
    · subst w
      have h' := ih k (w := 0) ⟨le_rfl,hd⟩ (by linarith only [h])
      linarith only [h',h0]
    cases k with
    | zero =>
      have := Finset.sum_nonneg (s := s) (fun j _ => (ha j).1)
      norm_num at h
      exact False.elim (eq (le_antisymm (by linarith) hle))
    | succ k =>
      push_cast at h ⊢
      have h' := ih k (w := D+w-a i) ⟨by linarith [hu.2,hw.1],by linarith⟩
        (by linarith only [h])
      have b := move_pair hf hw.1 le_rfl hle hu.2 (v := D+w-a i) (by ring)
      linarith only [h',b]

def remainder (x u : ℝ) := -log (1-√u/x) - √u/x

lemma remainder_properties {D x : ℝ} (hd : 0 ≤ D) (h : D < x) :
    ConvexOn ℝ (Icc 0 (D^2)) (remainder x) ∧
    ∀ u ∈ Icc 0 (D^2), 0 ≤ remainder x u := by
  have hx := hd.trans_lt h
  have hs {u : ℝ} (hu : u ≤ D^2) := (Real.sqrt_le_iff.mpr ⟨hd,hu⟩).trans_lt h
  have hp {u : ℝ} (hu : u ≤ D^2) := sub_pos.mpr ((div_lt_one hx).mpr (hs hu))
  have deriv' (u : ℝ) (hu : u ∈ interior (Icc 0 (D^2))) :
      HasDerivAt (remainder x) (1/(2*x*(x-√u))) u := by
    rw [interior_Icc] at hu
    have i := (Real.hasDerivAt_sqrt hu.1.ne').div_const x
    have hh := hp hu.2.le
    refine ((((i.const_sub 1).log hh.ne').neg).sub i).congr_deriv ?_
    have := sqrt_pos_of_pos hu.1
    have := sub_pos.mpr (hs hu.2.le)
    field_simp
    ring
  constructor
  · have hc : ContinuousOn (remainder x) (Icc 0 (D^2)) := by
      have c : Continuous (fun u : ℝ => √u/x) := by fun_prop
      exact (((continuousOn_const (s := Icc 0 (D^2)) (c := (1:ℝ))).sub c.continuousOn).log (fun _ hu =>
        (hp hu.2).ne')).neg.sub c.continuousOn
    apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) hc
      (fun u hu => (deriv' u hu).differentiableAt.differentiableWithinAt)
    intro u hu v hv huv
    rw [(deriv' u hu).deriv,(deriv' v hv).deriv]
    rw [interior_Icc] at hv
    exact one_div_le_one_div_of_le
      (mul_pos (by positivity) (sub_pos.mpr (hs hv.2.le)))
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (sqrt_le_sqrt huv) _) (by positivity))
  · intro u hu
    unfold remainder
    linarith only [log_le_sub_one_of_pos (hp hu.2)]

variable {n : ℕ} {a : Fin n → ℝ}

lemma sq_cap (ha : Speeds a) {d : ℝ} (hd : 0 ≤ d) (hb : ∀ i, a i ≤ d)
    (j : ℕ) (hj : 1-j*d ∈ Icc 0 d) : q a ≤ j*d^2+(1-j*d)^2 :=
  pack hd (f := fun z => z^2) ((convexOn_pow 2).subset Icc_subset_Ici_self (convex_Icc _ _))
    (fun z _ => sq_nonneg z) (by norm_num) a (fun i => ⟨(ha.1 i).le,hb i⟩)
    Finset.univ j hj (by rw [ha.2]; linarith)

def common (D w l : ℝ) (k : ℕ) (x : ℝ) :=
  if x ≤ D then x else x*(1-(1-D/x)^k*(1-w/x)*exp (-l/x))

/-- The squared mass transfer loses the first moment. Add back its
known value 1/x before exponentiating, as in equation (common). -/
lemma common_major (ha : Speeds a) {D w : ℝ} {k : ℕ} (hd : 0 ≤ D) (hw : w ∈ Icc 0 D)
    (hb : ∀ i, a i ≤ D) (hq : q a ≤ k*D^2+w^2) {x : ℝ} (hx : 0 < x) :
    x*(1-∏ i, max (1-a i/x) 0) ≤ common D w (1-k*D-w) k x := by
  unfold common
  split
  · exact mul_le_of_le_one_right hx.le (sub_le_self _ (Finset.prod_nonneg
      (fun _ _ => le_max_right _ _)))
  next h =>
    have hd' := lt_of_not_ge h
    obtain ⟨hf,hn⟩ := remainder_properties hd hd'
    have hsq {u : ℝ} (hu : u ∈ Icc 0 D) : u^2 ∈ Icc 0 (D^2) :=
      ⟨sq_nonneg _,pow_le_pow_left₀ hu.1 hu.2 2⟩
    have b := pack (sq_nonneg D) hf hn (by simp [remainder]) (fun i => a i^2)
      (fun i => hsq ⟨(ha.1 i).le,hb i⟩) Finset.univ k (hsq hw) hq
    unfold remainder at b
    simp only [Real.sqrt_sq (ha.1 _).le,Real.sqrt_sq hd,Real.sqrt_sq hw.1,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, ha.2] at b
    have pos {u : ℝ} (h : u ≤ D) := sub_pos.mpr ((div_lt_one hx).mpr (h.trans_lt hd'))
    apply mul_le_mul_of_nonneg_left _ hx.le
    apply sub_le_sub_left
    simp only [max_eq_left (pos (hb _)).le]
    apply (Real.log_le_log_iff (mul_pos
      (mul_pos (pow_pos (pos le_rfl) k) (pos hw.2)) (exp_pos _))
      (Finset.prod_pos fun i _ => pos (hb i))).mp
    rw [log_mul (mul_pos (pow_pos (pos le_rfl) k) (pos hw.2)).ne' (exp_pos _).ne',log_exp,
      log_mul (pow_pos (pos le_rfl) k).ne' (pos hw.2).ne',log_pow,
      log_prod (fun i _ => (pos (hb i)).ne')]
    simp only [div_eq_mul_inv] at b ⊢
    linarith only [b]

end Sharp.FO.Big
