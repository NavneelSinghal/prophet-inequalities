module

public import ProphetSecretary.Proofs.Windows.StripKernelChain
public import ProphetSecretary.Proofs.Windows.StripQuote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interpreting a strip at the grid coordinates of one recurrence step.
The same upper bound works if the distinguished reward is suppressed. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.Poly
open Set Single Kernel
open Sharp.Windows.Strip TimeHinge
set_option maxHeartbeats 600000

variable {p : Input} {row : Row} {z : Poly.Strip} {a : Test} {u v : ℝ} {D : Bool} {i j : ℕ}

theorem Complete.range (h : Complete a z) :
    PackedMoment.Lanes.Valid z.l z.r ∧ z.a < z.e ∧ z.e ≤ 4000 := by
  obtain ⟨_,h'⟩ := h.applies 0 ⟨le_rfl,zero_le_one⟩
  exact ⟨h'.cols,h'.time,h'.last⟩

theorem Strip.prob_eq (hl : PackedMoment.Lanes.Valid z.l z.r)
    (hj : 0 < j) (hw : (j:ℝ)/1000 = line u (PackedPrice.prob z.l) (PackedPrice.prob z.r)) :
    z.x u = j/1000 ∧ z.b u = ((j-1:ℕ):ℝ)/1000 := by
  unfold line PackedPrice.prob at hw
  unfold Strip.x Strip.b lin
  rw [Nat.cast_sub hl.1,Nat.cast_sub (hl.1.trans hl.2.1),Nat.cast_sub hj,Nat.cast_one]
  constructor <;> linarith only [hw]

theorem Complete.bound (h : Complete (p.full row) z) (hu : u ∈ Icc (0:ℝ) 1)
    (ha : z.a ≤ i) (hi : i ≤ z.e-1) (hj : 0 < j) (hj' : j ≤ 1000)
    (hw : (p.full row).u j = line u (PackedPrice.prob z.l) (PackedPrice.prob z.r))
    {c : Fee} {s : ℝ} (hs : 0 ≤ s) (hfee : c.credit ≤ s*z.debit u) :
    term (p.full row) D i j ≤ z.off u + z.speed u*((p.full row).t (i+1)-z.start) ∧
    c.credit ≤ s*(1-(p.full row).u j)*(p.full row).debit i j := by
  obtain ⟨w,H⟩ := h.applies u hu
  have Hx : z.x u = (p.full row).u j ∧ z.b u = (p.full row).u (j-1) :=
    Strip.prob_eq H.cols hj hw
  have hb := H.bracket
  have hc := H.control
  have hd := H.debit
  have ht := H.stop
  have hprev := h.enter u hu
  rw [Hx.2] at hb ht
  rw [Hx.1,Hx.2] at hc hprev
  rw [Hx.1] at hd
  have hlt : i+1 ≤ z.e := by have := H.time; omega
  have hm : i < (p.full row).m := hlt.trans H.last
  have h₀ : z.start ≤ (p.full row).t (i+1) := by
    change ((z.a:ℝ)+1)/4000 ≤ (↑(i+1:ℕ):ℝ)/↑(4000:ℕ)
    norm_num
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr ha]
  have h₁ : (p.full row).t (i+1) ≤ z.finish := by
    change (↑(i+1:ℕ):ℝ)/↑(4000:ℕ) ≤ (z.e:ℝ)/4000
    rw [Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt) (by norm_num)
  refine ⟨?_,hd.credit H.setup hm hj hj' hb H.lower ht h₁ hs hfee⟩
  have hstop := ht.imp_right (fun h => h₁.trans_lt h)
  let t := z.off u + z.speed u*((p.full row).t (i+1)-z.start)
  let b : Ends := ⟨t,t⟩
  have he : surface 0 0 b b b = t := by simp [surface,quad,Ends.eval,line,b]
  exact (term_strip (D:=D) H.setup hm hb hc hprev hstop h₀ he.ge).trans_eq he

theorem block_coord {s d : ℕ} (a : ℕ) (hd : d < s) :
    (d:ℝ)/((s:ℝ)-1) ∈ Icc (0:ℝ) 1 ∧
    tick (a+d) = line ((d:ℝ)/((s:ℝ)-1)) (tick a) (tick (a+s-1)) := by
  rcases Nat.eq_or_lt_of_le (show 1 ≤ s by omega) with rfl|hs
  · have : d = 0 := by omega
    simp [this,line]
  have h : (0:ℝ) < (s:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hs)
  have he : (d:ℝ)/((s:ℝ)-1)*((s:ℝ)-1) = d := div_mul_cancel₀ _ h.ne'
  refine ⟨⟨div_nonneg (Nat.cast_nonneg _) h.le,(div_le_iff₀ h).mpr ?_⟩,?_⟩
  · rw [one_mul,le_sub_iff_add_le]
    exact_mod_cast hd
  · unfold tick line
    rw [Nat.cast_add,Nat.cast_sub (show 1 ≤ a+s by omega),Nat.cast_add,Nat.cast_one]
    linarith only [he]

end Sharp.Windows.StripDP.Poly
