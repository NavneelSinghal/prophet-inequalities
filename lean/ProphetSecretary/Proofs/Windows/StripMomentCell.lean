module

public import ProphetSecretary.Proofs.Windows.StripMomentShift
public import ProphetSecretary.Proofs.Windows.StripQuadrature
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pairing reflected points within one cell gives a lower midpoint bound
for the unweighted moments and an upper bound for moments weighted by H. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.PackedMoment
open Set MeasureTheory Single

private theorem reflect {l r : ℝ} {f : ℝ → ℝ}
    (hi : IntervalIntegrable f volume l r) :
    (∫ t in l..r, f t + f (l+r-t)) = 2 * ∫ t in l..r, f t := by
  have hj := (hi.comp_sub_left (l+r)).symm
  rw [add_sub_cancel_right,add_sub_cancel_left] at hj
  rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_comp_sub_left,
    add_sub_cancel_right,add_sub_cancel_left,two_mul]

private theorem pair_lower {u v m : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : 0 ≤ m)
    (hs : 2*m ≤ u+v) (h : ℕ) : 2*m^h ≤ u^h+v^h := by
  have hp := (convexOn_pow (𝕜 := ℝ) h).2 (show u ∈ Ici 0 from hu)
    (show v ∈ Ici 0 from hv) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hp
  linarith only [hp, pow_le_pow_left₀ hm (show m ≤ 1/2*u+1/2*v by linarith) h]

private theorem pair_upper {u v w a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : u+v ≤ w) (hp : 0 ≤ a+b) (h : ℕ) (ho : (a-b)*(u^h-v^h) ≤ 0) :
    a*u^h+b*v^h ≤ (a+b)*w^h / (if h = 0 then 1 else 2) := by
  by_cases hh : h = 0
  · simp [hh]
  rw [ite_eq_right hh]
  have hw := (pow_add_pow_le hu hv hh).trans (pow_le_pow_left₀ (add_nonneg hu hv) hs h)
  linarith only [ho, mul_le_mul_of_nonneg_left hw hp]

def distance (L : ℝ → ℝ) (r C t : ℝ) := C * ∫ u in t..r, L u

theorem cell_bounds {a : Test} (ha : a.valid) (hm : Kernel.Mesh a)
    {i : ℕ} (hi : i < a.m) {C : ℝ} (hc : 0 ≤ C) (h : ℕ) :
    let l := a.t i
    let r := a.t (i+1)
    let G := distance a.p.L r C
    (r-l)*G ((l+r)/2)^h ≤ (∫ t in l..r, G t^h) ∧
    (∫ t in l..r, a.p.H t * G t^h) ≤
      (r-l)*(a.p.H l+a.p.H r)*G l^h / (if h = 0 then 2 else 4) := by
  intro l r G
  have v : Grid.Valid a := ⟨ha⟩
  have hlr : l < r := v.t_mono (Nat.lt_succ_self _)
  have hr : r ∈ unit := v.t_unit hi
  have hl : 0 ≤ l := (v.t_unit (Nat.le_of_lt hi)).1
  have sub : Icc l r ⊆ unit := Icc_subset_Icc hl hr.2
  have cl : ContinuousOn a.p.L (Icc l r) := v.hp.1.1.mono sub
  have cg : ContinuousOn G (Icc l r) := by
    have hh := intervalIntegral.continuousOn_primitive_interval_left
      (a := l) (b := r) (μ := volume) (f := a.p.L) (by
        rw [uIcc_of_le hlr.le]; exact cl.integrableOn_Icc)
    rw [uIcc_of_le hlr.le] at hh
    exact continuousOn_const.mul hh
  have ng (t) (ht : t ∈ Icc l r) : 0 ≤ G t :=
    mul_nonneg hc (intervalIntegral.integral_nonneg ht.2
      (fun z hz => (v.L (sub ⟨ht.1.trans hz.1,hz.2⟩)).le))
  have nh (t) (ht : t ∈ Icc l r) : 0 ≤ a.p.H t := by
    have hh := H_mono v.hp (show (0:ℝ) ∈ unit from ⟨le_rfl,zero_le_one⟩)
      (sub ht) (sub ht).1
    simpa only [Weights.H,intervalIntegral.integral_same] using hh
  have ag : AntitoneOn G (Icc l r) := by
    intro x hx y hy hxy
    have hZ := zeta_mono v.hp.1.1 (fun _ hz => (v.L hz).le) zero_le_one hr
      (show x ∈ Icc 0 r from ⟨hl.trans hx.1,hx.2⟩) ⟨hl.trans hy.1,hy.2⟩ hxy
    simp only [ζ,one_mul] at hZ
    exact mul_le_mul_of_nonneg_left (by linarith only [hZ]) hc
  let d := (a.p.L r - a.p.L l)/(r-l)
  have hd : d ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (v.hp.2.2.1 (sub (left_mem_Icc.mpr hlr.le)) hr hlr.le))
    (sub_nonneg.mpr hlr.le)
  have eq (t) (ht : t ∈ Icc l r) :
      G t = C*((r-t)*(a.p.L l+d*((t+r)/2-l))) := by
    rw [← Prefix.int_line]
    refine congrArg (C * ·) (intervalIntegral.integral_congr ?_)
    rw [uIcc_of_le ht.2]
    exact fun z hz => Prefix.affine_line hlr (hm.L i hi) ⟨ht.1.trans hz.1,hz.2⟩
  have hmid : (l+r)/2 ∈ Icc l r := ⟨by linarith, by linarith⟩
  have refl (t) (ht : t ∈ Icc l r) : l+r-t ∈ Icc l r :=
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hG : IntervalIntegrable (fun t => G t ^ h) volume l r :=
    (cg.pow h).intervalIntegrable_of_Icc (μ := volume) hlr.le
  have hH : IntervalIntegrable (fun t => a.p.H t * G t ^ h) volume l r :=
    (((H_cont v.hp).mono sub).mul (cg.pow h)).intervalIntegrable_of_Icc
    (μ := volume) hlr.le
  have mirror {f : ℝ → ℝ} (hf : IntervalIntegrable f volume l r) :
      IntervalIntegrable (fun t => f t + f (l+r-t)) volume l r := by
    have hh := (hf.comp_sub_left (l+r)).symm
    rw [add_sub_cancel_right,add_sub_cancel_left] at hh
    exact hf.add hh
  constructor
  · have hh := intervalIntegral.integral_mono_on hlr.le
      (intervalIntegrable_const (c := 2*G ((l+r)/2)^h)) (mirror hG)
      (fun t ht => pair_lower (ng t ht) (ng _ (refl t ht)) (ng _ hmid) (by
        rw [eq _ hmid,eq _ ht,eq _ (refl t ht)]
        linarith only [mul_nonneg (mul_nonneg hc (neg_nonneg.mpr hd))
          (sq_nonneg (t-(l+r)/2))]) h)
    rw [reflect hG,intervalIntegral.integral_const,smul_eq_mul] at hh
    linarith only [hh]
  · have hh := intervalIntegral.integral_mono_on hlr.le (mirror hH)
      (intervalIntegrable_const (c := (a.p.H l+a.p.H r)*G l^h / (if h = 0 then 1 else 2)))
      (by
        intro t ht
        have hu := refl _ ht
        have e : a.p.H l + a.p.H r = a.p.H t + a.p.H (l+r-t) := by
          have he := div_mul_cancel₀ (a.p.H r-a.p.H l) (sub_pos.mpr hlr).ne'
          rw [Prefix.affine_line hlr (hm.H i hi) ht, Prefix.affine_line hlr (hm.H i hi) hu]
          linarith only [he]
        rw [e]
        refine pair_upper (ng _ ht) (ng _ hu) ?_ (add_nonneg (nh _ ht) (nh _ hu)) h ?_
        · rw [eq _ ht,eq _ hu,eq _ (left_mem_Icc.mpr hlr.le)]
          linarith only [mul_nonneg (mul_nonneg hc (neg_nonneg.mpr hd))
            (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))]
        rcases le_total t (l+r-t) with ht'|ht'
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (H_mono v.hp (sub ht) (sub hu) ht'))
            (sub_nonneg.mpr (pow_le_pow_left₀ (ng _ hu) (ag ht hu ht') h))
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (H_mono v.hp (sub hu) (sub ht) ht'))
            (sub_nonpos.mpr (pow_le_pow_left₀ (ng _ ht) (ag hu ht ht') h)))
    rw [reflect hH,intervalIntegral.integral_const,smul_eq_mul] at hh
    split_ifs at hh ⊢ <;> linarith only [hh]

def up (a b : ℕ) := Nat.div (Nat.add a (Nat.sub b 1)) b

theorem down_le (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ a / (b:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)).mpr
  exact_mod_cast Nat.div_mul_le_self a b

theorem le_up (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ) / b ≤ up a b := by
  apply (div_le_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)).mpr
  have h : a + (b-1) ≤ b * up a b + (b-1) :=
    (Nat.div_le_iff_le_mul_add_pred hb).mp le_rfl
  rw [Nat.mul_comm] at h
  exact_mod_cast Nat.le_of_add_le_add_right h

def powDown (a b : ℕ) : ℕ → ℕ
  | 0 => 1000000000000
  | h+1 => powDown a b h * a / b

def powUp (a b : ℕ) : ℕ → ℕ
  | 0 => 1000000000000
  | h+1 => up (powUp a b h * a) b

theorem powers (a : ℕ) {b : ℕ} (hb : 0 < b) (h : ℕ) :
    (powDown a b h : ℝ) ≤ 1000000000000 * ((a:ℝ)/b)^h ∧
    1000000000000 * ((a:ℝ)/b)^h ≤ powUp a b h := by
  induction h with
  | zero => simp [powDown, powUp]
  | succ h ih =>
    have hn : (0:ℝ) ≤ (a:ℝ)/b := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [powDown, powUp, pow_succ, ← mul_assoc]
    constructor
    · refine (down_le _ hb).trans ?_
      rw [Nat.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right ih.1 hn
    · refine le_trans ?_ (le_up _ hb)
      rw [Nat.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right ih.2 hn

def cellT (m y h : ℕ) := powDown m (4*y) h / 4000

def cellQ (d y ds h : ℕ) :=
  up (powUp d y h * ds) (if h = 0 then 32000000000000000 else 64000000000000000)

/-- Convert the cell bounds to the rounded additions used by the checker.
Here d is the increment in the cumulative numerator, m is L₀ + 3L₁
and ds is the sum of the two cumulative weight numerators. -/
theorem cell_round {a : Test} (ha : a.valid) (hm : Kernel.Mesh a)
    (hm₀ : a.m = 4000) {i : ℕ} (hi : i < a.m) {C : ℝ} (hc : 0 ≤ C)
    (m d ds : ℕ) {y : ℕ} (hy : 0 < y)
    (hmid : distance a.p.L (a.t (i+1)) C (Prefix.mid a i) = (m:ℝ)/(4*y))
    (hl : distance a.p.L (a.t (i+1)) C (a.t i) = (d:ℝ)/y)
    (hds : a.p.H (a.t i) + a.p.H (a.t (i+1)) = (ds:ℝ)/4000000000000)
    (h : ℕ) :
    let G := distance a.p.L (a.t (i+1)) C
    (cellT m y h : ℝ) ≤ 1000000000000 * (∫ t in a.t i..a.t (i+1), G t^h) ∧
    1000000000000 * (∫ t in a.t i..a.t (i+1), a.p.H t * G t^h) ≤ cellQ d y ds h := by
  have v : Grid.Valid a := ⟨ha⟩
  have hw := v.width i
  rw [hm₀, Nat.cast_ofNat] at hw
  obtain ⟨ht,hq⟩ := cell_bounds ha hm hi hc h
  unfold Prefix.mid at hmid
  rw [hw,hmid] at ht
  rw [hw,hds,hl] at hq
  constructor
  · refine (down_le _ (by decide : 0 < 4000)).trans ?_
    have hp := (powers m (Nat.mul_pos (by decide : 0 < 4) hy) h).1
    push_cast at hp ⊢
    linarith only [ht,hp]
  · unfold cellQ
    refine le_trans ?_ (le_up _ (by split <;> decide))
    have hp := mul_le_mul_of_nonneg_right (powers d hy h).2 (Nat.cast_nonneg (α := ℝ) ds)
    split_ifs at hq ⊢ <;> push_cast <;> linarith only [hq,hp]

/-- Recover the checker inputs directly from the two endpoint values of L
in billionths and the cumulative weight sum in units of 1/(4000·10⁹). -/
theorem cell_contribution {a : Test} (ha : a.valid) (hm : Kernel.Mesh a)
    (hm₀ : a.m = 4000) {i : ℕ} (hi : i < a.m) (u v ds : ℕ) {y : ℕ} (hy : 0 < y)
    (hu : a.p.L (a.t i) = (u:ℝ)/1000000000)
    (hv : a.p.L (a.t (i+1)) = (v:ℝ)/1000000000)
    (hds : a.p.H (a.t i) + a.p.H (a.t (i+1)) = (ds:ℝ)/4000000000000)
    (h : ℕ) :
    let G := distance a.p.L (a.t (i+1)) (8000000000000/y)
    (cellT (u+3*v) y h : ℝ) ≤ 1000000000000 * (∫ t in a.t i..a.t (i+1), G t^h) ∧
    1000000000000 * (∫ t in a.t i..a.t (i+1), a.p.H t * G t^h) ≤
      cellQ (u+v) y ds h := by
  have val : Grid.Valid a := ⟨ha⟩
  have hw := val.width i
  rw [hm₀, Nat.cast_ofNat] at hw
  have hlr := val.t_mono (Nat.lt_succ_self i)
  let l := a.t i
  let r := a.t (i+1)
  let slope := (a.p.L r - a.p.L l)/(r-l)
  have he : (∫ t in l..r, a.p.L t) = (r-l)*(a.p.L l+slope*((l+r)/2-l)) := by
    rw [← Prefix.int_line]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hlr.le]
    exact fun _ ht => Prefix.affine_line hlr (hm.L i hi) ht
  have hd : slope*(r-l) = a.p.L r-a.p.L l := div_mul_cancel₀ _ (sub_pos.mpr hlr).ne'
  have he' : (∫ t in a.t i..a.t (i+1), a.p.L t) =
      ((u:ℝ)+v)/8000000000000 := by
    have heq : (∫ t in l..r, a.p.L t) = (r-l)*(a.p.L l+a.p.L r)/2 := by
      linarith only [he,congrArg (· * (r-l)) hd]
    unfold l r at heq
    rw [heq,hw,hu,hv]
    ring
  have hz := Prefix.mid_zeta ha hm hi (Nat.lt_succ_self i)
  unfold ζ at hz
  rw [he',intervalIntegral.integral_same,hm₀, Nat.cast_ofNat,hu,hv] at hz
  have hz' : (∫ t in Prefix.mid a i..a.t (i+1), a.p.L t) =
      ((u:ℝ)+3*v)/32000000000000 := by linarith only [hz]
  refine cell_round ha hm hm₀ hi
    (div_nonneg (by norm_num : (0:ℝ) ≤ 8000000000000) (Nat.cast_nonneg _))
    _ _ _ hy ?_ ?_ hds h
  · rw [distance,hz']
    push_cast
    ring
  · rw [distance,he']
    push_cast
    ring

/-- Unnormalize by the h-th power of the accumulated integral and
convert the output units from trillionths to billionths. -/
theorem scale (t q y h : ℕ) {T Q : ℝ}
    (ht : (t:ℝ) ≤ 1000000000000*T) (hq : 1000000000000*Q ≤ (q:ℝ)) :
    ((t * powDown y 8000000000000 h / 1000000000000000 : ℕ) : ℝ) ≤
      1000000000 * T * ((y:ℝ)/8000000000000)^h ∧
    1000000000 * Q * ((y:ℝ)/8000000000000)^h ≤
      (up (q * powUp y 8000000000000 h) 1000000000000000 : ℝ) := by
  obtain ⟨hl,hu⟩ := powers y (by decide : 0 < 8000000000000) h
  push_cast at hl hu
  have hn := pow_nonneg (div_nonneg (Nat.cast_nonneg (α := ℝ) y)
    (by norm_num : (0:ℝ) ≤ 8000000000000)) h
  constructor
  · refine (down_le _ (by decide : 0 < 1000000000000000)).trans ?_
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) t),
      mul_le_mul_of_nonneg_right ht hn]
  · refine le_trans ?_ (le_up _ (by decide : 0 < 1000000000000000))
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) q),
      mul_le_mul_of_nonneg_right hq hn]

end Sharp.Windows.StripDP.PackedMoment
