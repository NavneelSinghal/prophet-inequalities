module

public import ProphetSecretary.Proofs.Windows.StripKernelPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Set MeasureTheory Real
open scoped Topology
namespace Sharp.Windows.StripDP.Kernel
open Single

variable {G F : Fn} {b hi lo x y : ℝ}

namespace Flow

def bound₃ (y v : ℝ) := y/2*(v+v^2)
def bound₄ (y v : ℝ) := y/3*(v+v^2+v^3)

private lemma affine {d m : ℝ} (hd : 0 < d) (hm : 0 ≤ m)
    (hy : 0 ≤ y) (he : d+m*y=1) :
    (∫ x in (0:ℝ)..y, 1/(d+m*x)^3) = bound₃ y (1/d) ∧
    (∫ x in (0:ℝ)..y, 1/(d+m*x)^4) = bound₄ y (1/d) := by
  rcases hm.eq_or_lt with rfl | hm
  · simp only [zero_mul,add_zero] at he
    simp [he,intervalIntegral.integral_const,bound₃,bound₄]
    constructor <;> ring
  have hp (x : ℝ) (hx : x ∈ Icc 0 y) := add_pos_of_pos_of_nonneg hd (mul_nonneg hm.le hx.1)
  have hc : ContinuousOn (fun x => d+m*x) (Icc 0 y) := by fun_prop
  have hl (k : ℕ) (hk : 0 < (k:ℝ)) :
      (∫ x in (0:ℝ)..y, 1/(d+m*x)^(k+1)) = (1/d^k - 1)/(k*m) := by
    let f x := -(1/(d+m*x)^k)/(k*m)
    have hfc : ContinuousOn f (Icc 0 y) :=
      (continuousOn_const.div (hc.pow _) (fun x hx =>
        pow_ne_zero _ (hp x hx).ne')).neg.div_const _
    have hi : IntervalIntegrable (fun x => 1/(d+m*x)^(k+1)) volume 0 y :=
      (continuousOn_const.div (hc.pow _) (fun x hx =>
        pow_ne_zero _ (hp x hx).ne')).intervalIntegrable_of_Icc hy
    have hf (x : ℝ) (hx : x ∈ Ioo 0 y) : HasDerivAt f (1/(d+m*x)^(k+1)) x := by
      have hh := hp x (Ioo_subset_Icc_self hx)
      have hd' := (((hasDerivAt_id' x).const_mul m).const_add d).pow k
      convert (((hasDerivAt_const x (1:ℝ)).div hd' (pow_ne_zero _ hh.ne')).neg.div_const
        ((k:ℝ)*m)) using 1
      cases k with
      | zero => simp at hk
      | succ k =>
        simp only [Nat.succ_sub_one,pow_succ,Pi.pow_apply]
        field_simp
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy hfc hf hi]
    simp only [f,he,one_pow,mul_zero,add_zero,div_one]; ring
  constructor
  · rw [hl 2 (by norm_num)]
    unfold bound₃
    norm_num
    field_simp
    linear_combination -(1+d) * he
  · rw [hl 3 (by norm_num)]
    unfold bound₄
    norm_num
    field_simp
    linear_combination -(1+d+d^2) * he

variable (h : Positive G b hi)
include h

theorem upper (hd : AntitoneOn G unit) (hy : 0 < hi) {v : ℝ}
    (hv : 1/ζ G b hi 0 ≤ v) :
    J G (fun _ => 1) b 3 hi ≤ bound₃ hi v ∧
    J G (fun _ => 1) b 4 hi ≤ bound₄ hi v := by
  let d := ζ G b hi 0
  let m := b*(∫ u in (0:ℝ)..hi, G u) / hi
  have hp : 0 < d := h.zpos _ (left_mem_Icc.mpr hy.le)
  have hm : 0 ≤ m := div_nonneg (mul_nonneg h.hb
    (intervalIntegral.integral_nonneg hy.le fun _ hw => (h.pos _ (h.sub hw)).le)) hy.le
  have he : d+m*hi=1 := by unfold d m ζ; rw [div_mul_cancel₀ _ hy.ne',sub_add_cancel]
  have hline (x : ℝ) (hx : x ∈ Icc 0 hi) : d+m*x ≤ ζ G b hi x := by
    have hi' := int h hx
    have hj : IntervalIntegrable G volume x hi :=
      (h.cont.mono (Icc_subset_Icc hx.1 h.hy.2)).intervalIntegrable_of_Icc hx.2
    have h₀ := intervalIntegral.integral_mono_on hx.1 (f:=fun _ => G x)
      intervalIntegrable_const hi' (fun y hy => hd (h.sub ⟨hy.1,hy.2.trans hx.2⟩) (h.sub hx) hy.2)
    have h₁ := intervalIntegral.integral_mono_on hx.2 (g:=fun _ => G x)
      hj intervalIntegrable_const (fun y hy => hd (h.sub hx) (h.sub ⟨hx.1.trans hy.1,hy.2⟩) hy.1)
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h₀
    rw [intervalIntegral.integral_const,smul_eq_mul] at h₁
    have hl : (∫ u in (0:ℝ)..hi, G u)*x ≤ hi*(∫ u in (0:ℝ)..x, G u) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hi' hj]
      linarith only [mul_le_mul_of_nonneg_left h₁ hx.1,
        mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hx.2)]
    unfold d m ζ
    rw [← intervalIntegral.integral_interval_sub_left (int h (right_mem_Icc.mpr hy.le)) hi',
      div_mul_eq_mul_div,← le_sub_iff_add_le',div_le_iff₀ hy]
    linarith only [mul_le_mul_of_nonneg_left hl h.hb]
  have ht (k : ℕ) :
      J G (fun _ => 1) b k hi ≤ ∫ x in (0:ℝ)..hi, 1/(d+m*x)^k := by
    have hc : ContinuousOn (fun x => d+m*x) (Icc 0 hi) := by fun_prop
    have hh (x : ℝ) (hx : x ∈ Icc 0 hi) := add_pos_of_pos_of_nonneg hp (mul_nonneg hm hx.1)
    exact intervalIntegral.integral_mono_on hy.le
      ((continuousOn_const.div (h.zcont.pow k) (fun x hx =>
        pow_ne_zero _ (h.zpos x hx).ne')).intervalIntegrable_of_Icc hy.le)
      ((continuousOn_const.div (hc.pow k) (fun x hx =>
        pow_ne_zero _ (hh x hx).ne')).intervalIntegrable_of_Icc hy.le)
      (fun x hx => one_div_le_one_div_of_le (pow_pos (hh x hx) _)
        (pow_le_pow_left₀ (hh x hx).le (hline x hx) _))
  obtain ⟨h₃,h₄⟩ := affine hp hm hy.le he
  have hv' : 0 ≤ 1/d := one_div_nonneg.mpr hp.le
  have h₂ := add_le_add hv (pow_le_pow_left₀ hv' hv 2)
  exact ⟨(ht 3).trans (h₃.le.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))),
    (ht 4).trans (h₄.le.trans (mul_le_mul_of_nonneg_left
      (add_le_add h₂ (pow_le_pow_left₀ hv' hv 3)) (by positivity)))⟩


def curve (k : ℕ) (r B : ℝ) := (k:ℝ)*r*(1+((k:ℝ)+1)*r*B)

theorem slope {k : ℕ} {r B : ℝ} (hd : AntitoneOn G unit)
    (hl : lo ∈ Icc 0 hi) (hr : b*G lo ≤ r) (hB : J G (fun _ => 1) b (k+2) hi ≤ B)
    (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) (hxy : x ≤ y) :
    rise G (fun _ => 1) b k y - rise G (fun _ => 1) b k x ≤ curve k r B * (y-x) := by
  have hs : Icc lo hi ⊆ Icc 0 hi := Icc_subset_Icc hl.1 le_rfl
  have hb (t : ℝ) (ht : t ∈ Icc 0 hi) := mul_nonneg h.hb (h.pos t (h.sub ht)).le
  have hr' := (hb _ hl).trans hr
  have hr₀ (t : ℝ) (ht : t ∈ Icc lo hi) : b*G t ≤ r :=
    (mul_le_mul_of_nonneg_left (hd (h.sub hl) (h.sub (hs ht)) ht.1) h.hb).trans hr
  have hc : ContinuousOn (fun _ : ℝ => (1:ℝ)) unit := continuousOn_const
  have hn : ∀ t ∈ unit, 0 ≤ (fun _ : ℝ => (1:ℝ)) t := fun _ _ => zero_le_one
  have hi' := rise_int h hc (k+1) (hs hx) (hs hy) hxy
  have hm := J_mono h hc hn (k+2)
  have he (t : ℝ) (ht : t ∈ Icc x y) :
      rise G (fun _ => 1) b (k+1) t ≤ 1+((k:ℝ)+1)*r*B := by
    have hu := Icc_subset_Icc hx.1 hy.2 ht
    unfold rise
    rw [Nat.cast_add,Nat.cast_one,mul_assoc _ b]
    exact add_le_add_right (mul_le_mul (mul_le_mul_of_nonneg_left (hr₀ _ hu) (by positivity))
      ((hm (hs hu) (right_mem_Icc.mpr h.hy.1) hu.2).trans hB)
      (J_nonneg h hn _ (hs hu)) (by positivity)) _
  have hh := intervalIntegral.integral_mono_on hxy hi'
    (intervalIntegrable_const (c := 1+((k:ℝ)+1)*r*B)) he
  rw [← step h hc (k+1) (hs hx) (hs hy),intervalIntegral.integral_const,smul_eq_mul] at hh
  have h₀ := mul_le_mul_of_nonneg_left (hd (h.sub (hs hx)) (h.sub (hs hy)) hxy) h.hb
  have h₁ := mul_le_mul_of_nonneg_right h₀ (J_nonneg h hn (k+1) (hs hx))
  have h₂ := mul_le_mul_of_nonneg_right (hr₀ _ hy)
    (sub_nonneg.mpr (J_mono h hc hn (k+1) (hs hx) (hs hy) hxy))
  unfold rise curve
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left hh (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hr')]

omit h in
theorem line_in {z : ℝ} (hl : lo ≤ hi) (hz : z ∈ Icc (0:ℝ) 1) :
    line z lo hi ∈ Icc lo hi := by
  unfold line
  constructor
  · linarith only [mul_nonneg hz.1 (sub_nonneg.mpr hl)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hl)]

omit h in
private theorem tang (c d x y z : ℝ) :
    (∫ w in x..y, c+d*(w-z)) = c*(y-x)+d*((y-z)^2-(x-z)^2)/2 := by
  have hi : Continuous (fun w : ℝ => d*(w-z)) := by fun_prop
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul]
  ring

theorem lower_chord {k : ℕ} {r B z : ℝ} (hd : AntitoneOn G unit)
    (hl : lo ∈ Icc 0 hi) (hr : b*G lo ≤ r) (hB : J G (fun _ => 1) b (k+2) hi ≤ B)
    (hz : z ∈ Icc (0:ℝ) 1) :
    line z (J G (fun _ => 1) b k lo) (J G (fun _ => 1) b k hi) -
      curve k r B * (hi-lo)^2/8 ≤ J G (fun _ => 1) b k (line z lo hi) := by
  let m := line z lo hi
  let c := curve k r B
  let d := rise G (fun _ => 1) b k m
  have hm : m ∈ Icc lo hi := line_in hl.2 hz
  have hu : m ∈ Icc 0 hi := ⟨hl.1.trans hm.1, hm.2⟩
  have h₁ := right_mem_Icc.mpr h.hy.1
  have ht : Continuous (fun w : ℝ => d+c*(w-m)) := by fun_prop
  have hc : ContinuousOn (fun _ : ℝ => (1:ℝ)) unit := continuousOn_const
  have hp := intervalIntegral.integral_mono_on hm.1 (ht.intervalIntegrable _ _)
    (rise_int h hc k hl hu hm.1) fun w hw => by
      have hw' : w ∈ Icc lo hi := ⟨hw.1,hw.2.trans hm.2⟩
      change d+c*(w-m) ≤ _
      have hs : d - rise G (fun _ => 1) b k w ≤ c*(m-w) := slope h hd hl hr hB hw' hm hw.2
      linarith only [hs]
  have hq := intervalIntegral.integral_mono_on hm.2 (rise_int h hc k hu h₁ hm.2)
    (ht.intervalIntegrable _ _) fun w hw => by
      have hw' : w ∈ Icc lo hi := ⟨hm.1.trans hw.1,hw.2⟩
      change _ ≤ d+c*(w-m)
      have hs : rise G (fun _ => 1) b k w - d ≤ c*(w-m) := slope h hd hl hr hB hm hw' hw.1
      linarith only [hs]
  rw [tang,← step h hc k hl hu] at hp
  rw [tang,← step h hc k hu h₁] at hq
  have hr' := (mul_nonneg h.hb (h.pos _ (h.sub hl)).le).trans hr
  have hB' := (J_nonneg h (F:=fun _ => 1) (fun _ _ => zero_le_one) _ h₁).trans hB
  have hc' : 0 ≤ c := by unfold c curve; positivity
  change _ - c * (hi-lo)^2/8 ≤ _
  unfold m at hp hq
  unfold line at hp hq ⊢
  linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hz.2),
    mul_le_mul_of_nonneg_left hq hz.1,
    mul_nonneg hc' (mul_nonneg (sq_nonneg (hi-lo)) (sq_nonneg (2*z-1)))]

end Flow
end Sharp.Windows.StripDP.Kernel

