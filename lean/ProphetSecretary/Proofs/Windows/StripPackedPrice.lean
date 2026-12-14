module

public import ProphetSecretary.Proofs.Common.PackedOrder
public import ProphetSecretary.Proofs.Windows.StripCharge
public import ProphetSecretary.Proofs.Windows.StripRow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The probability correction in tools/window_price_pack.py.

For an actual row, check cellOK once at each of the 4000 indices. It
compares a cached lower slope with the signed charge ordinates directly,
so adding a common offset to all ordinates is unnecessary. The packed
test checks every visited cell, including both ends. The price theorem
still requires two lower price lines in time. In particular it does not
verify the area sums or their time interpolation surcharges. -/

@[expose] public section
open Set
namespace Sharp.Windows.Strip.PackedPrice
open StripChord WeightsMesh StripDP PackedOrder

def cellOK (p : Input) (data i : ℕ) : Bool :=
  let v := digit data 40 i
  let j := i*22/4000
  let test := fun k => (v:ℤ) ≤ p.weight i + 22*(p.charge (k+1)-p.charge k)
  decide (v < 2^36 ∧ test j ∧
    ((j+1 ≤ (i+1)*22/4000 ∧ j+1 < 22) → test (j+1)))

def rangeOK (data low u z : ℕ) : Bool :=
  decide (u ≤ z ∧ z < 4000 ∧ low < 2^36) &&
    cmp (low * ones 40 (z+1-u)) (slice data u 40 (z+1-u)) (ones 40 (z+1-u) <<< 39)

def index (i j : ℕ) := i*(1000-j)/1000

/-- b and h are the first and last time indices, inclusive. -/
def check (data low b h l r : ℕ) : Bool :=
  decide (b ≤ h ∧ h < 4000 ∧ l ≤ r ∧ r ≤ 1000) &&
    rangeOK data low (index b r) (index h l)

def extra (low b l r : ℕ) := low*b*(r-l)^2*2^26/16000000000

noncomputable section
variable {p : Input} {row : Row} {data low u z b h l r : ℕ}

private theorem read_cell (cells : ∀ i < 4000, cellOK p data i = true)
    (ok : rangeOK data low u z = true) {i j : ℕ} (hi : u ≤ i) (hi' : i ≤ z)
    (hj : j < 22) (ho : j*4000/22 ≤ i ∧ i ≤ ((j+1)*4000-1)/22) :
    (low:ℝ)/S ≤ scaled p.weight i + 22 * (scaled p.charge (j+1)-scaled p.charge j) := by
  simp only [rangeOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hu,hz,hl⟩,hc⟩ := ok
  simp only [cellOK,decide_eq_true_eq] at cells
  have hd : ∀ k < z+1-u, digit data 40 (u+k) < 2^39 := by
    intro k hk
    exact lt_trans (cells _ (show u+k < 4000 by omega)).1 (by decide)
  have he := lower_bound (w:=39) (lt_trans hl (by decide)) hd hc (i-u) (by omega)
  rw [Nat.add_sub_of_le hi] at he
  have hh : (low:ℤ) ≤ p.weight i + 22*(p.charge (j+1)-p.charge j) := by
    refine le_trans (Int.ofNat_le.mpr he) ?_
    have ht := cells i (by omega)
    have hcases : j = i*22/4000 ∨
        (j = i*22/4000+1 ∧ i*22/4000+1 ≤ (i+1)*22/4000) := by omega
    rcases hcases with h|⟨h,h'⟩
    · rw [h]; exact ht.2.1
    · rw [h]; exact ht.2.2 ⟨h',by omega⟩
  have hx := div_le_div_of_nonneg_right (Int.cast_le (R:=ℝ) |>.mpr hh) S_pos.le
  push_cast at hx
  unfold scaled
  rwa [add_div,mul_div_assoc,sub_div] at hx

/-- Check only subintervals of positive length. A shared grid point
does not force a slope constraint from a cell outside the range. -/
private theorem pieces {a : Test} {x y : ℝ} {f : Fn} (hm : 0 < a.m)
    (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y)
    (localStep : ∀ i < a.m, ∀ s t, x ≤ s → t ≤ y → s < t →
      a.t i ≤ s → t ≤ a.t (i+1) → f s ≤ f t) : f x ≤ f y := by
  have aux (n : ℕ) (hn : n ≤ a.m) : ∀ t, x ≤ t → t ≤ y → t ≤ a.t n → f x ≤ f t := by
    induction n with
    | zero =>
      intro t ht _ he
      rw [node_zero] at he
      exact (congrArg f (ht.antisymm (he.trans hx))).le
    | succ i ih =>
      intro t ht ht' he
      rcases ht.eq_or_lt with rfl|ht
      · exact le_rfl
      rcases le_or_gt t (a.t i) with h|h
      · exact ih (by omega) t ht.le ht' h
      rcases le_or_gt (a.t i) x with h'|h'
      · exact localStep i hn x t le_rfl ht' ht h' he
      exact (ih (by omega) _ h'.le (h.le.trans ht') le_rfl).trans
        (localStep i hn _ t h'.le ht' h le_rfl he)
  exact aux _ le_rfl _ hxy le_rfl (hy.trans_eq (node_end hm).symm)

theorem slope (cells : ∀ i < 4000, cellOK p data i = true)
    (ok : rangeOK data low u z = true) (row : Row) :
    Slope (p.full row).p.Z ((low:ℝ)/S) ((p.test row).t u) ((p.test row).t (z+1)) := by
  have hm := p.size row
  have hc : 0 < (chargeGrid (p.test row)).m := by change 0 < 22; decide
  have hz : z+1 ≤ (p.test row).m := by
    simp only [rangeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1.2.1
  have ht := node_mono hm
  let f := fun t => (p.test row).p.Z t - (low:ℝ)/S*t
  intro x hx y hy hxy
  have hx' := ((node_zero _).ge.trans (ht.monotone (Nat.zero_le u))).trans hx.1
  have hy' := (hy.2.trans (ht.monotone hz)).trans_eq (node_end hm)
  suffices f x ≤ f y by
    change (low:ℝ)/S*(y-x) ≤ (p.test row).p.Z y - (p.test row).p.Z x
    unfold f at this
    linarith only [this]
  apply pieces hm hx' hy' hxy
  intro i hi s t hxs hty hst his hti
  have hil := ht.lt_iff_lt.mp (hx.1.trans_lt (hxs.trans_lt (hst.trans_le hti)))
  have hir := ht.lt_iff_lt.mp (his.trans_lt (hst.trans_le (hty.trans hy.2)))
  apply pieces hc (hx'.trans hxs) (hty.trans hy') hst.le
  intro j hj v w hsv hwt hvw hjv hwj
  have hv := his.trans hsv
  have hw := hwt.trans hti
  have hov := overlap hm (hjv.trans_lt (hvw.trans_le hw)) (hv.trans_lt (hvw.trans_le hwj))
  have hs := read_cell cells ok (i:=i) (j:=j) (by omega) (by omega) hj hov
  have sh := p.shape row
  unfold f
  rw [Weights.Z,Weights.Z,sh.H hm hi ⟨hv,hvw.le.trans hw⟩,
    sh.H hm hi ⟨hv.trans hvw.le,hw⟩,
    sh.ell.at_node hc hj (x:=v) ⟨hjv,hvw.le.trans hwj⟩,
    sh.ell.at_node hc hj (x:=w) ⟨hjv.trans hvw.le,hwj⟩]
  simp only [p.ell,show (chargeGrid (p.test row)).m = 22 from rfl,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hvw.le)]

def time (i : ℕ) := (i:ℝ)/4000
def prob (j : ℕ) := (j:ℝ)/1000
def correction (low b l r : ℕ) := (extra low b l r : ℝ) / (2^26 * (S:ℝ))

theorem index_bounds (i j : ℕ) (hj : j ≤ 1000) :
    time (index i j) ≤ time i * (1 - prob j) ∧
    time i * (1 - prob j) ≤ time (index i j + 1) := by
  have hlo : index i j * 1000 ≤ i*(1000-j) := Nat.div_mul_le_self _ _
  have hhi : i*(1000-j) ≤ (index i j + 1) * 1000 := by unfold index; omega
  have hl := Nat.cast_le (α:=ℝ) |>.mpr hlo
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hhi
  push_cast [Nat.cast_sub hj] at hl hh
  unfold time prob
  push_cast
  constructor <;> linarith only [hl,hh]

theorem correction_bound (hl : l ≤ r) :
    correction low b l r ≤ ((low:ℝ)/S) * time b * (prob r - prob l)^2 / 4 := by
  have he : extra low b l r * 16000000000 ≤ low*b*(r-l)^2*2^26 :=
    Nat.div_mul_le_self _ _
  have hx := Nat.cast_le (α:=ℝ) |>.mpr he
  push_cast [Nat.cast_sub hl] at hx
  norm_num [correction,time,prob,S]
  linarith only [hx]

theorem checked_slope (cells : ∀ i < 4000, cellOK p data i = true)
    (ok : check data low b h l r = true) (row : Row) :
    Slope (p.full row).p.Z ((low:ℝ)/S)
      (time b * (1 - prob r)) (time h * (1 - prob l)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  have hh := ok.1.2.2.2
  have hs := slope cells ok.2 row
  have he (k : ℕ) : (p.test row).t k = time k := by
    norm_num [Test.t,Input.test,time]
  rw [he,he] at hs
  exact hs.mono (index_bounds _ _ hh).1 (index_bounds _ _ (ok.1.2.2.1.trans hh)).2

variable {pl pr : Ends} {t x v : ℝ}

/-- Convert the packed check and the two lower endpoint lines into the
price bound for any probability in the strip. The time parameter v is
shared with the supplied endpoint bounds. -/
theorem price (mesh : (p.full row).valid) (cells : ∀ i < 4000, cellOK p data i = true)
    (ok : check data low b h l r = true)
    (hb : time b ≤ t) (hh : t ≤ time h) (hx : x ∈ Icc (0:ℝ) 1)
    (hp : pl.eval v ≤ Grid.J (p.full row) t (prob l))
    (hq : pr.eval v ≤ Grid.J (p.full row) t (prob r)) :
    surface x v pl (pl.middle pr (correction low b l r)) pr ≤
      Grid.J (p.full row) t (line x (prob l) (prob r)) := by
  have hs := checked_slope cells ok row
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨_,hh',hlr,hr⟩,_⟩ := ok
  have ht : t ∈ unit := by
    refine ⟨le_trans (by unfold time; positivity) hb, hh.trans ?_⟩
    exact (div_le_one (by norm_num : (0:ℝ) < 4000)).mpr (by exact_mod_cast hh'.le)
  apply strip_price mesh ht hb hh _ _ _ hx _ hs hp hq (correction_bound hlr)
  · unfold prob; positivity
  · exact (div_le_one (by norm_num : (0:ℝ) < 1000)).mpr (by exact_mod_cast hr)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hlr) (by norm_num)
  · exact div_nonneg (Nat.cast_nonneg _) S_pos.le

/-- Apply the same check to a DP cell. The remaining numerical inputs
are the two endpoint price bounds, the upper kernel control, and three
fee comparisons. The endpoint bounds may come from Ends.of_surcharge. -/
theorem charge (mesh : (p.full row).valid) (cells : ∀ i < 4000, cellOK p data i = true)
    (ok : check data low b h l r = true)
    {i j : ℕ} {D : Bool} (hi : i < (p.full row).m) (hj : 0 < j)
    (hb : time b ≤ (p.full row).t i) (hh : (p.full row).t i ≤ time h)
    (hx : x ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
    (hw : (p.full row).u j = line x (prob l) (prob r))
    (hp : pl.eval v ≤ Grid.J (p.full row) ((p.full row).t i) (prob l))
    (hq : pr.eval v ≤ Grid.J (p.full row) ((p.full row).t i) (prob r))
    {k₀ k₁ k₂ : Ends} {c d e : Fee}
    (hk : term (p.full row) D i j ≤ surface x v k₀ k₁ k₂)
    (hc : Pays c k₀ pl) (hd : Pays d k₁ (pl.middle pr (correction low b l r)))
    (he : Pays e k₂ pr) :
    (p.full row).charge D i j ≤ line v (Fee.blend x c d e).first (Fee.blend x c d e).last := by
  have hs := checked_slope cells ok row
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨_,_,hlr,hr⟩,_⟩ := ok
  refine charge_inside mesh hi hj hb hh ?_ ?_ ?_ hx hv hw
    (div_nonneg (Nat.cast_nonneg _) S_pos.le) hs hp hq (correction_bound hlr) hk hc hd he
  · unfold prob; positivity
  · exact (div_le_one (by norm_num : (0:ℝ) < 1000)).mpr (by exact_mod_cast hr)
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hlr) (by norm_num)

end
end Sharp.Windows.Strip.PackedPrice
