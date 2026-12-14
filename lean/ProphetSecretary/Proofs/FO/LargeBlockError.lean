module

public import ProphetSecretary.Proofs.FO.LargeBlock
public import ProphetSecretary.Proofs.FO.LargeLog
public import ProphetSecretary.Proofs.FO.DistinguishedStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
open Real Set
namespace Sharp.FO.Large

/-! free-order.tex:2225–2255. The calculations of R and the score
are exact once the clipped arguments and logarithms are rounded.
Each difference has two rounded inputs. -/

variable {u : ℝ} {a b : ℕ}

private theorem floor_error (hu : 0 ≤ u) (ha : a = ⌊u*scale⌋₊) :
    |(a:ℝ)/scale-u| ≤ 1/(scale:ℝ) := by
  have hs := block_scale_pos
  subst a
  rw [show ∀ x y : ℝ, x/scale-y=(x-y*scale)/scale from fun x y => by rw [sub_div,mul_div_cancel_right₀ _ hs.ne'],abs_div,abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (u*scale)],
    by linarith [Nat.floor_le (mul_nonneg hu hs.le)]⟩

private theorem log_error (hu : u ∈ Icc (0:ℝ) 0.74544034)
    (ha : a = ⌊u*scale⌋₊) (hb : b = loss a) :
    |(b:ℝ)/scale-Big.H u| ≤ 40010/(scale:ℝ) := by
  have hs := block_scale_pos
  subst b a
  unfold Big.H
  have hx := loss_floor hu
  rw [show ∀ x y : ℝ, x/scale-y=(x-y*scale)/scale from fun x y => by rw [sub_div,mul_div_cancel_right₀ _ hs.ne'],abs_div,abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  exact abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩

private theorem clip_scale (a b : ℕ) :
    ((a-b:ℕ):ℝ)/scale = max ((a:ℝ)/scale-(b:ℝ)/scale) 0 := by
  rw [← sub_div]
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h,max_eq_left (div_nonneg (sub_nonneg.mpr (by exact_mod_cast h))
      block_scale_pos.le)]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,
    max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h))
      block_scale_pos.le)]

private theorem clip_error {x y e : ℝ} (ha : |(a:ℝ)/scale-x| ≤ e)
    (hb : |(b:ℝ)/scale-y| ≤ e) :
    |((a-b:ℕ):ℝ)/scale-max 0 (x-y)| ≤ 2*e := by
  rw [clip_scale,max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show (a:ℝ)/scale-b/scale-(x-y) = (a/scale-x)-(b/scale-y) by ring,two_mul]
  exact (abs_sub _ _).trans (add_le_add ha hb)

namespace BlockData
variable {g : Polygon} {p : LocalScore} {N : ℕ → Node} {B c i j : ℕ}
    (d : BlockData g p N B c)
include d

theorem height_range {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    p.a*t ∈ Icc (0:ℝ) 0.74544034 :=
  ⟨mul_nonneg p.ha.1.le ht.1,(mul_le_of_le_one_right p.ha.1.le ht.2).trans d.ha.le⟩

private theorem R_eval (hi : i ≤ g.m) (v : Level) :
    (R c (N i) v:ℝ)/(scale:ℝ)^3 =
      Big.nodeP p (g.x i)*((↑(v.H-(N i).hb:ℕ):ℝ)/scale) -
        g.x i*p.cost*((↑(v.u-(N i).b:ℕ):ℝ)/scale) := by
  rw [← d.hP i hi,d.hx i hi,d.hc]
  unfold R
  push_cast
  ring

theorem R_error (hi : i ≤ g.m) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {v : Level} (hu : v.u = ⌊p.a*t*scale⌋₊) (hH : v.H = loss v.u) :
    |(R c (N i) v:ℝ)/(scale:ℝ)^3 - Big.R p (g.x i) (p.a*t)| ≤
      g.x i * ((2*40010+2)/(scale:ℝ)) := by
  rw [d.R_eval hi,Big.R]
  rcases (g.nod_nonneg hi).eq_or_lt with hx|hx
  · rw [← hx]
    simp [Big.nodeP]
  have hcut : Big.cut p (g.x i) ∈ Icc (0:ℝ) 0.74544034 := d.ha ▸ Big.cut_mem p _
  have harg := d.height_range ht
  have hb := d.hb i hi hx
  have hlog := clip_error (log_error harg hu hH) (log_error hcut hb (d.hhb i hi))
  have hinput := clip_error (floor_error harg.1 hu) (floor_error hcut.1 hb)
  have hp := Big.nodeP_mem p hx.le
  have h₁ := mul_le_mul hp.2 hlog (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (mul_le_of_le_one_right hx.le p.hc.2) hinput
    (abs_nonneg _) (by positivity)
  have h₀ := mul_nonneg hx.le p.hc.1.le
  rw [sub_sub_sub_comm,← mul_sub,← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hp.1,abs_of_nonneg h₀]
  exact (add_le_add h₁ h₂).trans (le_of_eq (by ring))

private theorem block_eval (hj : j ≤ g.m) (hij : i ≤ j) (v : Level) :
    (block B c (N i) (N j) v:ℝ)/one =
      (g.x j-g.x i)*((v.H:ℝ)/scale) +
      p.B*((R c (N j) v:ℝ)/(scale:ℝ)^3 - (R c (N i) v:ℝ)/(scale:ℝ)^3) := by
  have hx : (N i).x ≤ (N j).x := by
    rcases hij.eq_or_lt with rfl|h
    · exact le_rfl
    exact (d.x_lt hj h).le
  rw [d.hx i (hij.trans hj),d.hx j hj,d.hB]
  unfold block one
  push_cast [Nat.cast_sub hx]
  have := block_scale_pos
  field_simp


theorem block_error (hj : j ≤ g.m) (hij : i ≤ j)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {v : Level}
    (hu : v.u = ⌊p.a*t*scale⌋₊) (hH : v.H = loss v.u) :
    |(block B c (N i) (N j) v:ℝ)/one - g.block p i j t| ≤ (err:ℝ)/one := by
  have hi := hij.trans hj
  have hxi := (g.nod_le le_rfl hi).trans d.hX
  have hxj := (g.nod_le le_rfl hj).trans d.hX
  have hw : g.x j-g.x i ≤ 2048 := (sub_le_self _ (g.nod_nonneg hi)).trans hxj
  have herr := log_error (d.height_range ht) hu hH
  have h₁ := mul_le_mul hw herr (abs_nonneg _) (by norm_num)
  have h₂ := (d.R_error hi ht hu hH).trans
    (mul_le_mul_of_nonneg_right hxi (by positivity))
  have h₃ := (d.R_error hj ht hu hH).trans
    (mul_le_mul_of_nonneg_right hxj (by positivity))
  rw [d.block_eval hj hij,Big.block_formula g p hj hij ht,add_sub_add_comm,← mul_sub,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (g.nod_le hj hij)),abs_of_nonneg p.hB,
    sub_sub_sub_comm]
  refine (add_le_add h₁ (mul_le_mul d.hBmax ((abs_sub _ _).trans (add_le_add h₃ h₂))
    (abs_nonneg _) (by norm_num))).trans ?_
  norm_num [err,one,scale]

end BlockData
end Sharp.FO.Large

namespace Sharp.FO.Large.BlockData
open Real Set
variable {g : Polygon} {p : LocalScore} {N : ℕ → Node} {B c : ℕ}
    (d : BlockData g p N B c)
include d

/-- At the final vertex the argument of the logarithm uses the reciprocal
of the grid endpoint. Natural subtraction can only enlarge the upper
bound if the last product exceeds the first. -/
theorem tail_le :
    (1+p.B)*g.x g.m*(-log (1-p.a/g.x g.m))-p.B*p.cost*p.a ≤
    (cap B c (N g.m).x:ℝ)/(scale:ℝ)^3 := by
  have hs := block_scale_pos
  have hx := zero_lt_one.trans_le g.last
  have hx' : 0 < (N g.m).x := by
    rw [d.hx _ le_rfl] at hx
    exact_mod_cast (div_pos_iff_of_pos_right hs).mp hx
  have hu : p.a/g.x g.m ∈ Icc (0:ℝ) 0.74544034 :=
    ⟨div_nonneg p.ha.1.le hx.le, (div_le_self p.ha.1.le g.last).trans d.ha.le⟩
  have he : A*scale/(N g.m).x = ⌊p.a/g.x g.m*scale⌋₊ := by
    rw [block_floor _ _ hx',d.hx _ le_rfl,d.ha,Nat.cast_mul,block_A]
    congr 1
    field_simp
  have hlog : -log (1-p.a/g.x g.m) ≤
      ((loss (A*scale/(N g.m).x)+40010:ℕ):ℝ)/scale := by
    rw [he,le_div_iff₀ hs,Nat.cast_add,Nat.cast_ofNat,neg_mul,mul_comm,← neg_mul]
    exact (loss_floor hu).2
  have hB := p.hB
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hlog (by positivity)) le_rfl) ?_
  have hsub (x y : ℕ) : (x:ℝ)-y ≤ ((x-y:ℕ):ℝ) := by
    rcases le_total x y with h|h
    · exact (sub_nonpos.mpr (by exact_mod_cast h)).trans (Nat.cast_nonneg _)
    · rw [Nat.cast_sub h]
  refine le_trans ?_ (div_le_div_of_nonneg_right (hsub _ _) (pow_nonneg hs.le 3))
  rw [d.hB,d.hx _ le_rfl,d.hc,d.ha]
  push_cast
  rw [block_A]
  apply le_of_eq
  field_simp


end Sharp.FO.Large.BlockData
