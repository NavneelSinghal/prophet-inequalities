module

public import ProphetSecretary.Proofs.FO.LargeBlockError
public import ProphetSecretary.Proofs.FO.LargeDP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
open Real Set
namespace Sharp.FO.Large

/-! free-order.tex:2256–2285. We test the two partial-cell corrections
separately. The right-hand side of each comparison uses the proposed
integer suffix bounds, and the denominator of its ratio is positive. -/

namespace BlockData
variable {g : Polygon} {p : LocalScore} {N : ℕ → Node} {B c i j k l r : ℕ}
    (d : BlockData g p N B c)

private theorem one_pos : (0:ℝ) < one := by
  unfold one
  exact_mod_cast pow_pos (show (0:ℕ) < scale by decide) 4

private theorem score_error {F : ℝ} {a b : Node} {v : Level}
    (h : |(block B c a b v:ℝ)/one-F| ≤ (err:ℝ)/one) :
    (plus B c a b v:ℝ)-minus B c a b v-err ≤ F*one ∧
    F*one ≤ (plus B c a b v:ℝ)-minus B c a b v+err := by
  have he : (block B c a b v:ℝ) = (plus B c a b v:ℝ)-minus B c a b v := by
    rw [split_block]
    push_cast
    rfl
  rw [he,show ∀ x : ℝ, x/one-F=(x-F*one)/one from fun x => by
    rw [sub_div,mul_div_cancel_right₀ _ one_pos.ne'],abs_div,abs_of_pos one_pos,
    div_le_div_iff_of_pos_right one_pos] at h
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

include d

private theorem estimate (hj : j ≤ g.m) (hij : i < j) (hr : r ≤ g.m) (hlr : l < r) :
    let v := level (N l) (N r)
    (plus B c (N i) (N j) v:ℝ)-minus B c (N i) (N j) v-err ≤
        g.block p i j (g.ht l r)*one ∧
    g.block p i j (g.ht l r)*one ≤
        (plus B c (N i) (N j) v:ℝ)-minus B c (N i) (N j) v+err := by
  exact score_error (d.block_error (v := level (N l) (N r)) hj hij.le
    (g.ht_mem hr hlr) (d.input_eq hr hlr) rfl)

theorem basic_bound (hj : j ≤ g.m) (hij : i < j)
    (hb : basic B c (N i) (N j) = true) :
    g.block p i j (g.ht i j)*one ≤ ((N i).D:ℝ)-(N j).D := by
  let v := level (N i) (N j)
  rw [basic] at hb
  have h : (N j).D + plus B c (N i) (N j) v + err ≤
      (N i).D + minus B c (N i) (N j) v := Nat.ble_eq.mp hb
  have he := (d.estimate hj hij hj hij).2
  have hr := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hr
  unfold v at hr
  linarith only [he,hr]

theorem width_nat (hj : j ≤ g.m) (hij : i < j) :
    (↑((N j).x-(N i).x:ℕ):ℝ) = g.width i j*scale := by
  rw [Nat.cast_sub (d.x_lt hj hij).le,Polygon.width,d.hx j hj,d.hx i (hij.le.trans hj),
    ← sub_div,div_mul_cancel₀ _ block_scale_pos.ne']

private theorem charged_cast (hk : k+1 ≤ g.m) (hr : r ≤ g.m) (hlr : l < r)
    (hc : charged B c (N i) (N j) (N k) (N (k+1)) (N l) (N r) = true) :
    let v := level (N i) (N j)
    let w := level (N l) (N r)
    let x := N i
    let y := N j
    let a := N k
    let b := N (k+1)
    let s := N l
    let t := N r
    ((y.D:ℝ)+plus B c x y v+3*err+plus B c a b w+minus B c a b v)*g.width l r +
        ((plus B c s t v:ℝ)+minus B c s t w+2*err)*g.width k (k+1) ≤
    ((x.D:ℝ)+minus B c x y v+minus B c a b w+plus B c a b v)*g.width l r +
        ((minus B c s t v:ℝ)+plus B c s t w)*g.width k (k+1) := by
  let v := level (N i) (N j)
  let w := level (N l) (N r)
  let x := N i
  let y := N j
  let a := N k
  let b := N (k+1)
  let s := N l
  let t := N r
  have h :
      (y.D+plus B c x y v+3*err+plus B c a b w+minus B c a b v)*(t.x-s.x) +
        (plus B c s t v+minus B c s t w+2*err)*(b.x-a.x) ≤
      (x.D+minus B c x y v+minus B c a b w+plus B c a b v)*(t.x-s.x) +
        (minus B c s t v+plus B c s t w)*(b.x-a.x) := Nat.ble_eq.mp hc
  have he := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at he
  rw [show (↑(t.x-s.x:ℕ):ℝ) = g.width l r*scale from d.width_nat hr hlr,
    show (↑(b.x-a.x:ℕ):ℝ) = g.width k (k+1)*scale from d.width_nat hk (Nat.lt_succ_self _),
    ← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,← add_mul,← add_mul,
    mul_le_mul_iff_left₀ block_scale_pos] at he
  exact he

theorem charged_bound (hj : j ≤ g.m) (hij : i < j) (hk : k+1 ≤ g.m)
    (hr : r ≤ g.m) (hlr : l < r)
    (hc : charged B c (N i) (N j) (N k) (N (k+1)) (N l) (N r) = true) :
    (g.block p i j (g.ht i j)+g.correction p i j k l r)*one ≤ ((N i).D:ℝ)-(N j).D := by
  have hw := g.width_pos hr hlr
  have hk' := g.width_pos hk (Nat.lt_succ_self _)
  have he := d.charged_cast hk hr hlr hc
  dsimp only at he
  have h₀ := mul_le_mul_of_nonneg_right (d.estimate hj hij hj hij).2 hw.le
  have h₁ := mul_le_mul_of_nonneg_right (d.estimate hk (Nat.lt_succ_self _) hr hlr).2 hw.le
  have h₂ := mul_le_mul_of_nonneg_right (d.estimate hk (Nat.lt_succ_self _) hj hij).1 hw.le
  have h₃ := mul_le_mul_of_nonneg_right (d.estimate hr hlr hr hlr).1 hk'.le
  have h₄ := mul_le_mul_of_nonneg_right (d.estimate hr hlr hj hij).2 hk'.le
  apply le_of_mul_le_mul_right _ hw
  rw [Polygon.correction,mul_right_comm _ (one:ℝ),add_mul,sub_mul,div_mul_cancel₀ _ hw.ne']
  linarith only [he,h₀,h₁,h₂,h₃,h₄]

end BlockData
end Sharp.FO.Large

namespace Sharp.FO.Large.BlockData
open Real Set
variable {g : Polygon} {p : LocalScore} {N : ℕ → Node} {B c i j : ℕ}
    (d : BlockData g p N B c)
include d

theorem tail_bound (hi : i ≤ g.m)
    (htail : (scale-(N i).C)*cap B c (N g.m).x ≤ (N i).D) :
    (1-g.F (g.x i))*((1+p.B)*g.x g.m*(-log (1-p.a/g.x g.m))-p.B*p.cost*p.a)*one ≤
      ((N i).D:ℝ) := by
  have hs := block_scale_pos
  have hf : g.F (g.x i) ≤ 1 :=
    (g.F_mono (g.nod_nonneg hi) (g.nod_nonneg le_rfl) (g.nod_le le_rfl hi)).trans
      (g.flat _ le_rfl).le
  have hC : (N i).C ≤ scale := by
    rw [d.hC i hi,div_le_one hs] at hf
    exact_mod_cast hf
  have htn := Nat.cast_le (α := ℝ) |>.mpr htail
  rw [Nat.cast_mul,Nat.cast_sub hC] at htn
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left d.tail_le (sub_nonneg.mpr hf)) one_pos.le).trans ?_
  rw [d.hC i hi,one,Nat.cast_pow]
  refine le_trans (le_of_eq ?_) htn
  field_simp


/-- The suffix estimates propagate to the required prefix inequality
by subtracting each suffix from the same initial value. -/
theorem dp (hj : j ≤ g.m) (hij : i < j)
    (hbasic : basic B c (N i) (N j) = true)
    (hpair : i+1 < j → checkPair B c (N i) (N (i+1)) (N (j-1)) (N j) = true)
    (htail : j = g.m → (scale-(N i).C)*cap B c (N j).x ≤ (N i).D)
    (hD : (N g.m).D = 0) :
    ((N 0).D - (N i).D : ℝ)/one + g.S p i j ≤ ((N 0).D - (N j).D : ℝ)/one := by
  have hb := d.basic_bound hj hij hbasic
  have hδ :
      (g.block p i j (g.ht i j) +
        (if j = i+1 then 0 else max 0 (max (g.correction p i j (j-1) i (j-1))
          (g.correction p i j i (i+1) j))))*one ≤ ((N i).D:ℝ)-(N j).D := by
    split
    · simpa only [add_zero] using hb
    · rename_i h
      have hp := hpair (by omega)
      rw [checkPair,Bool.and_eq_true,Bool.and_eq_true] at hp
      have hl := d.charged_bound hj hij (k := i) (by omega) hj (by omega) hp.1.2
      have hr := d.charged_bound hj hij (k := j-1) (by omega) (by omega) (by omega)
        (l := i) (r := j-1) (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ j)] using hp.2)
      rw [add_max,add_max,add_zero,max_mul_of_nonneg _ _ one_pos.le,
        max_mul_of_nonneg _ _ one_pos.le]
      exact max_le hb (max_le hr hl)
  have hv : g.S p i j*one ≤ ((N i).D:ℝ)-(N j).D := by
    unfold Polygon.S
    dsimp only
    split
    · rename_i he
      rw [max_mul_of_nonneg _ _ one_pos.le]
      refine max_le hδ ?_
      have ht := htail he
      rw [he] at ht ⊢
      rw [hD,Nat.cast_zero,sub_zero]
      exact d.tail_bound (hij.le.trans hj) ht
    · exact hδ
  rw [le_div_iff₀ one_pos,add_mul,div_mul_cancel₀ _ one_pos.ne']
  linarith only [hv]

end Sharp.FO.Large.BlockData
