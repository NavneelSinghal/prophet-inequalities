module

public import ProphetSecretary.Proofs.Windows.StripCharge
import Mathlib.Tactic.Linarith

/-! A common choice of the kernel tables, even if several strips give
different bounds at the same grid point. A cell needs only the largest
time and the smallest probability. The extremal values below are taken
over all feasible endpoints there. They are independent of the strip,
the charge and which of the two recurrences is being checked. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Sharp.Windows.StripDP.Kernel
open Single

variable {a : Test} {i j : ℕ} {Y b t c s x : ℝ} {D : Bool}

structure Setup (a : Test) : Prop where
  hg : a.g ∈ Ioo (0:ℝ) 1
  hp : a.p.valid a.g
  hl : ∀ y ∈ unit, 0 < a.p.L y

theorem setup (h : a.valid) : Setup a := by
  have ha : Grid.Valid a := ⟨h⟩
  exact ⟨ha.hg,ha.hp,fun _ hy => ha.L hy⟩

theorem Setup.positive (h : Setup a) (ht : t ≤ 1) (hb : 0 ≤ b)
    (hy : feasible a.p a.g t b Y) : Positive a.p.L b Y := by
  have hu : Y ∈ unit := ⟨hy.1.1,hy.1.2.trans ht⟩
  have h₀ : 0 < ζ a.p.L b Y 0 := sub_pos.mpr (hy.2.1.trans_lt h.hg.2)
  exact ⟨h.hp.1.1,hb,hu,h.hl,fun _ hz =>
    h₀.trans_le (zeta_mono h.hp.1.1 (fun _ hx => (h.hl _ hx).le) hb hu
      (left_mem_Icc.mpr hy.1.1) hz hz.1)⟩

theorem Setup.enlarge (h : Setup a) (ht : t ≤ 1) (hts : t ≤ s)
    (hc : 0 ≤ c) (hcb : c ≤ b) (hy : feasible a.p a.g t b Y) :
    feasible a.p a.g s c Y := by
  have hp := h.positive ht (hc.trans hcb) hy
  have ha (z : ℝ) (hz : z ∈ Icc 0 Y) : ζ a.p.L b Y z ≤ ζ a.p.L c Y z := by
    refine sub_le_sub_left (mul_le_mul_of_nonneg_right hcb ?_) _
    exact intervalIntegral.integral_nonneg hz.2 fun _ hw =>
      (h.hl _ (hp.sub ⟨hz.1.trans hw.1,hw.2⟩)).le
  have hi (d : ℝ) (hd : ∀ z ∈ Icc 0 Y, 0 < ζ a.p.L d Y z) :
      IntervalIntegrable (fun z => 1/ζ a.p.L d Y z) volume 0 Y :=
    (continuousOn_const.div (zeta_cont h.hp.1.1 d hp.hy)
      (fun z hz => (hd z hz).ne')).intervalIntegrable_of_Icc hy.1.1
  refine ⟨⟨hy.1.1,hy.1.2.trans hts⟩,le_trans ?_ hy.2.1,le_trans ?_ (hy.2.2.trans hts)⟩
  · exact mul_le_mul_of_nonneg_right hcb (intervalIntegral.integral_nonneg hy.1.1
      (fun _ hz => (h.hl _ (hp.sub hz)).le))
  · exact intervalIntegral.integral_mono_on hy.1.1
      (hi _ (fun z hz => (hp.zpos z hz).trans_le (ha z hz))) (hi _ hp.zpos)
      (fun z hz => one_div_le_one_div_of_le (hp.zpos z hz) (ha z hz))

private theorem scale_zeta (L : Fn) (b Y : ℝ) :
    ζ (fun y => b*L y) 1 Y = ζ L b Y := by
  ext y
  simp only [ζ,intervalIntegral.integral_const_mul,one_mul]

private theorem scale_kernel (p : Weights) (b Y : ℝ) :
    K p (fun y => b*p.L y) 1 Y = K p p.L b Y := by
  simp only [K,scale_zeta,one_mul]

private theorem scale_pos {L : Fn} (h : Positive L b Y) (hb : 0 < b) :
    Positive (fun y => b*L y) 1 Y := by
  refine ⟨continuousOn_const.mul h.cont,zero_le_one,h.hy,fun y hy => mul_pos hb (h.pos y hy),?_⟩
  rw [scale_zeta]
  exact h.zpos

/-- Absorb b in the lower profile to apply the comparison of the two
kernel averages. The case c=0 has only the endpoint atom. -/
theorem Setup.antitone (h : Setup a) (ht : t ≤ 1)
    (hc : 0 ≤ c) (hcb : c ≤ b) (hy : feasible a.p a.g t b Y) :
    K a.p a.p.L b Y ≤ K a.p a.p.L c Y := by
  have hp := h.positive ht (hc.trans hcb) hy
  rcases hc.eq_or_lt with he|hc
  · rw [← he,show K a.p a.p.L 0 Y = a.p.H Y by simp [K]]
    exact (hp.K_between h.hp).2
  have hq := h.positive ht hc.le (h.enlarge ht le_rfl hc.le hcb hy)
  rw [← scale_kernel,← scale_kernel _ c]
  exact (scale_pos hp (hc.trans_le hcb)).K_le (scale_pos hq hc)
    (fun z hz => mul_le_mul_of_nonneg_right hcb (hp.pos z hz).le) h.hp

def endpoints (a : Test) (i j : ℕ) :=
  {y | feasible a.p a.g (a.t (i+1)) (a.u (j-1)) y}

def values (a : Test) (i j : ℕ) :=
  K a.p a.p.L (a.u (j-1)) '' endpoints a i j

def tables (a : Test) : Test :=
  {a with upperK := fun i j => sSup (values a i j)
          lowerL := fun i j => sInf (a.p.L '' endpoints a i j)}

theorem u_nonneg (a : Test) (j : ℕ) : 0 ≤ a.u j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem t_unit (hi : i < a.m) : a.t (i+1) ∈ unit := by
  have hm : 0 < (a.m : ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  exact ⟨div_nonneg (Nat.cast_nonneg _) hm.le,(div_le_one hm).mpr
    (by exact_mod_cast (show i+1 ≤ a.m from hi))⟩

theorem Setup.zero (h : Setup a) (hi : i < a.m) (j : ℕ) : 0 ∈ endpoints a i j := by
  refine ⟨⟨le_rfl,(t_unit hi).1⟩,?_,?_⟩
  · simpa only [intervalIntegral.integral_same,mul_zero] using h.hg.1.le
  · simpa only [intervalIntegral.integral_same] using (t_unit hi).1

theorem Setup.bounded (h : Setup a) (hi : i < a.m) (j : ℕ) :
    BddAbove (values a i j) := by
  refine ⟨a.p.H 1,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have hp := h.positive (t_unit hi).2 (u_nonneg _ _) hy
  exact (hp.K_between h.hp).2.trans (H_mono h.hp hp.hy ⟨zero_le_one,le_rfl⟩ hp.hy.2)

theorem Setup.nonneg (h : Setup a) (hi : i < a.m) (j : ℕ) :
    0 ∈ lowerBounds (a.p.L '' endpoints a i j) := by
  rintro _ ⟨y,hy,rfl⟩
  exact (h.hl _ (h.positive (t_unit hi).2 (u_nonneg _ _) hy).hy).le

/-- This is the kernel part of Test.valid. It does not require the test
already to have valid tables. -/
theorem Setup.bounds (h : Setup a) (hi : i < a.m) (ht : t ∈ Icc (a.t i) (a.t (i+1)))
    (hb : b ∈ Icc (a.u (j-1)) 1) (hy : feasible a.p a.g t b Y) :
    K a.p a.p.L b Y ≤ (tables a).upperK i j ∧
      (tables a).lowerL i j ∈ Icc 0 (a.p.L Y) := by
  have ht' := ht.2.trans (t_unit hi).2
  have hy' : Y ∈ endpoints a i j := h.enlarge ht' ht.2 (u_nonneg a _) hb.1 hy
  exact ⟨(h.antitone ht' (u_nonneg a _) hb.1 hy).trans
    (le_csSup (h.bounded hi j) ⟨Y,hy',rfl⟩),
    le_csInf ((show (endpoints a i j).Nonempty from ⟨0,h.zero hi j⟩).image _) (h.nonneg hi j),
    csInf_le ⟨0,h.nonneg hi j⟩ ⟨Y,hy',rfl⟩⟩

theorem Setup.term_le (h : Setup a) (hi : i < a.m) (hx : 0 ≤ x)
    (hk : ∀ y ∈ endpoints a i j, a.u j * K a.p a.p.L (a.u (j-1)) y ≤ x) :
    term (tables a) D i j ≤ x := by
  unfold term
  split
  · exact hx
  change a.u j * sSup (values a i j) ≤ x
  rcases (u_nonneg a j).eq_or_lt with hz|hp
  · rw [← hz,zero_mul]; exact hx
  apply (le_div_iff₀' hp).mp
  refine csSup_le ⟨_,⟨0,h.zero hi j,rfl⟩⟩ ?_
  rintro _ ⟨y,hy,rfl⟩
  exact (le_div_iff₀' hp).mpr (hk y hy)

theorem Setup.debit_le (h : Setup a) (hi : i < a.m) (hj : 0 < j) {s : ℝ} (hs : 0 ≤ s)
    (hj' : j ≤ a.n)
    (hk : ∀ y ∈ endpoints a i j, x ≤ s*(1-a.u j)*a.u j*a.p.L y) :
    x ≤ s*(1-(tables a).u j)*(tables a).debit i j := by
  have hn : 0 < (a.n:ℝ) := by exact_mod_cast hj.trans_le hj'
  have hu : a.u j ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hj')
  have hp := mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hu)) (u_nonneg a j)
  rw [Test.debit,ite_eq_right hj.ne',mul_comm ((tables a).lowerL i j),← mul_assoc]
  change x ≤ s*(1-a.u j)*a.u j*sInf (a.p.L '' endpoints a i j)
  rcases hp.eq_or_lt with hz|hp
  · exact (hk 0 (h.zero hi j)).trans_eq (by rw [← hz,zero_mul,zero_mul])
  apply (div_le_iff₀' hp).mp
  refine le_csInf ⟨_,⟨0,h.zero hi j,rfl⟩⟩ ?_
  rintro _ ⟨y,hy,rfl⟩
  exact (div_le_iff₀' hp).mpr (hk y hy)

end Sharp.Windows.StripDP.Kernel
