module

public import ProphetSecretary.Extremal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.PS.CountLimit

theorem count_zero {G : Game} {B x : ℝ} (h : G.bounded B) (hx : B ≤ x) :
    G.count x = 0 := by
  have hz : ∀ μ : Law, (∀ᵐ t ∂μ, t ≤ B) → μ (Ioi x) = 0 := by
    intro μ hμ
    simpa only [ae_iff, not_le, Ioi] using hμ.mono (fun _ ht => ht.trans hx)
  rw [Game.count, measureReal_def, Game.intensity, add_apply,
    hz _ (h.2.2.2.1.mono fun _ ht => ht.2), zero_add, Measure.sum_apply _ measurableSet_Ioi]
  suffices (∑' i : ℕ, (if i ∈ G.active then (G.law i).restrict (Ioi 0) else 0) (Ioi x)) = 0 by
    rw [this, ENNReal.toReal_zero]
  apply tsum_eq_zero_iff.mpr
  intro i
  split
  · rename_i hi
    rw [Measure.restrict_apply measurableSet_Ioi]
    exact measure_mono_null inter_subset_left (hz _ (h.2.2.1 i hi).2)
  · simp

private theorem exp_bound {a : ℝ} (ha : 0.07 ≤ exp (-a)) : a ≤ 3 := by
  have h3 : 15 ≤ exp 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/6)
      (by linarith [add_one_le_exp (1/6)] : (7:ℝ)/6 ≤ exp (1/6)) 18
    rw [← exp_nat_mul] at h
    norm_num at h
    linarith
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at ha
  exact exp_le_exp.mp (by linarith)

/-- One application of the waiting policy at levels x and 1.2x. -/
theorem step {G : Game} {x : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hc : c < 0.723) (hJ : G.J ≤ 1) (herr : G.V - c * G.P ≤ 0.01*x)
    (hw : ∀ u ∈ Ioo (0:ℝ) 1,
      x*(1-exp (-u*G.count x))+c*(G.P-1.2*x)-u*(G.J+G.count (1.2*x)) ≤ G.V) :
    1 + G.count x ≤ 61/x * (1 + G.count (1.2*x)) := by
  let d := 1 + G.count (1.2*x)
  have hd : 1 ≤ d := le_add_of_nonneg_right measureReal_nonneg
  have hd' : 0 < d := zero_lt_one.trans_le hd
  let u := 0.05*x/d
  have hu : u ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (by positivity) hd', (div_lt_one hd').mpr (by linarith)⟩
  have hcost : u * (G.J + G.count (1.2*x)) ≤ 0.05*x :=
    (mul_le_mul_of_nonneg_left (add_le_add_left hJ _) hu.1.le).trans_eq
      (div_mul_cancel₀ _ hd'.ne')
  have hp : 0.07 ≤ exp (-(u * G.count x)) := by
    rw [← neg_mul]
    apply (mul_le_mul_iff_right₀ hx).mp
    linarith only [hw u hu, hcost, herr, mul_lt_mul_of_pos_right hc hx, hx]
  have h := exp_bound hp
  unfold u at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hd'] at h
  change 1 + G.count x ≤ 61/x*d
  rw [div_mul_eq_mul_div, le_div_iff₀ hx]
  linarith

variable {f : ℝ → ℕ → ℝ}

/-- Starting at y ≥ x, every increase of the level by a factor of 1.2
costs a factor at most 61/x. The rows at which the bounds start may depend
on the level. Combining the eventual bounds requires only finite induction. -/
theorem iterate (h0 : ∀ y ≥ (1:ℝ), ∀ᶠ k in atTop, f y k = 0)
    (hs : ∀ y ∈ Ioo (0:ℝ) 1, ∀ᶠ k in atTop, 1 + f y k ≤ 61/y * (1 + f (1.2*y) k))
    {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) (m : ℕ) {y : ℝ} (hy : x ≤ y)
    (hm : 1 ≤ 1.2^m * y) : ∀ᶠ k in atTop, 1 + f y k ≤ (61/x)^m := by
  have h61 : 1 ≤ 61/x := (le_div_iff₀ hx).mpr (by linarith)
  induction m generalizing y with
  | zero =>
    simp only [pow_zero, one_mul] at hm
    exact (h0 y hm).mono fun k hk => by simp [hk]
  | succ m ih =>
    by_cases h : 1 ≤ y
    · exact (h0 y h).mono fun k hk => by
        rw [hk, add_zero]
        exact one_le_pow₀ h61
    have hy' := hx.trans_le hy
    rw [pow_succ, mul_assoc] at hm
    filter_upwards [ih (by linarith : x ≤ 1.2*y) hm, hs y ⟨hy', lt_of_not_ge h⟩] with k hk he
    rw [pow_succ']
    exact he.trans ((mul_le_mul_of_nonneg_left hk (by positivity)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hx hy)
        (by positivity)))

private def levels (x : ℝ) : ℕ := ⌈log (1/x) / log 1.2⌉₊

private theorem levels_spec {x : ℝ} (hx : 0 < x) : 1 ≤ 1.2^(levels x) * x := by
  rw [← div_le_iff₀ hx, ← log_le_log_iff (by positivity) (by positivity), log_pow,
    ← div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 1.2))]
  exact Nat.le_ceil _

private theorem levels_bound {x : ℝ} (hx : 0 < x) (h1 : x < 1/61) :
    (levels x : ℝ) * log (61/x) ≤ 4 / log 1.2 * (1+log (1/x)^2) := by
  have hr : 0 < log 1.2 := log_pos (by norm_num)
  have hl : log 61 ≤ log (1/x) :=
    log_le_log (by norm_num) ((le_div_iff₀ hx).mpr (by linarith))
  have hr' : log 1.2 ≤ log (1/x) := (log_le_log (by norm_num) (by norm_num : (1.2:ℝ) ≤ 61)).trans hl
  have hq : 1 ≤ log (1/x) / log 1.2 := (le_div_iff₀ hr).mpr (by simpa only [one_mul] using hr')
  have hn : (levels x : ℝ) ≤ 2 * (log (1/x) / log 1.2) :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hq)).le.trans (by linarith)
  have hg : log (61/x) ≤ 2 * log (1/x) := by
    rw [show (61:ℝ)/x = 61*(1/x) by ring, log_mul (by norm_num) (by positivity)]
    linarith
  calc
    _ ≤ 2 * (log (1/x) / log 1.2) * (2 * log (1/x)) :=
      mul_le_mul hn hg (log_nonneg ((le_div_iff₀ hx).mpr (by linarith))) (by linarith)
    _ = 4 / log 1.2 * log (1/x)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem bounds (hf : ∀ x k, 0 ≤ f x k)
    (h0 : ∀ y ≥ (1:ℝ), ∀ᶠ k in atTop, f y k = 0)
    (hs : ∀ y ∈ Ioo (0:ℝ) 1, ∀ᶠ k in atTop, 1 + f y k ≤ 61/y * (1 + f (1.2*y) k)) :
    (∀ x > 0, BddAbove (range (f x))) ∧
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ x ∈ Ioo (0:ℝ) δ,
      log (1+limsup (f x) atTop) ≤ K*(1+log (1/x)^2) := by
  have he (x : ℝ) (hx : 0 < x) (h1 : x ≤ 1) :
      ∀ᶠ k in atTop, f x k ≤ (61/x)^(levels x) - 1 :=
    (iterate h0 hs hx h1 (levels x) le_rfl (levels_spec hx)).mono fun _ hk =>
      le_sub_iff_add_le.mpr ((add_comm _ _).trans_le hk)
  have hr : 0 < log 1.2 := log_pos (by norm_num)
  refine ⟨?_, 4 / log 1.2, 1/61, by positivity, by norm_num, ?_⟩
  · intro x hx
    rcases le_total x 1 with h|h
    · exact (isBoundedUnder_of_eventually_le (he x hx h)).bddAbove_range
    · exact (isBoundedUnder_of_eventually_le ((h0 x h).mono fun _ hk => hk.le)).bddAbove_range
  · rintro x ⟨hx, h1⟩
    have hu := he x hx (by linarith)
    have hlim := limsup_le_of_le (isCoboundedUnder_le_of_le atTop (hf x)) hu
    have hn : 0 ≤ limsup (f x) atTop :=
      le_limsup_of_le (isBoundedUnder_of_eventually_le hu) fun b hb => by
        obtain ⟨k, hk⟩ := hb.exists
        exact (hf x k).trans hk
    calc
      _ ≤ log ((61/x)^(levels x)) := log_le_log (by positivity) (by linarith)
      _ ≤ _ := by rw [log_pow]; exact levels_bound hx h1

/-- ps/at.tex:329–389. The waiting inequality and boundedness are needed
only for the tail of the sequence where the secretary value is at most one. -/
theorem counts (n : ℕ → ℕ) (X : (k : ℕ) → Family (n k))
    (hX : ∀ k, Valid (X k) ∧ prophet (X k) = 1)
    (hc : Tendsto (fun k => secretary (X k)) atTop (𝓝 c))
    (hc0 : 0 ≤ c) (hc1 : c < 0.723)
    (hclip : ∀ k, let G := clipped (X k)
      G.V ≤ secretary (X k) ∧ prophet (X k) ≤ G.P ∧ G.J ≤ G.V)
    (hb : ∀ k, secretary (X k) ≤ 1 → (clipped (X k)).bounded 1)
    (hw : ∀ k, (clipped (X k)).bounded 1 → ∀ x y u : ℝ, 0 < x → x < y → u ∈ Ioo (0:ℝ) 1 →
      let G := clipped (X k)
      x*(1-exp (-u*G.count x))+c*(G.P-y)-u*(G.J+G.count y) ≤ G.V) :
    let f := fun x k => (clipped (X k)).count x
    (∀ x > 0, BddAbove (range (f x))) ∧
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ x ∈ Ioo (0:ℝ) δ,
      log (1+limsup (f x) atTop) ≤ K*(1+log (1/x)^2) := by
  have he := hc.eventually (gt_mem_nhds (by linarith : c < 1))
  refine bounds (fun _ _ => measureReal_nonneg) (fun x hx =>
    he.mono fun k hk => count_zero (hb k hk.le) hx) ?_
  rintro x ⟨hx, h1⟩
  filter_upwards [he, hc.eventually (gt_mem_nhds (by linarith : c < c + 0.01*x))] with k hk he'
  obtain ⟨hv, hp, hj⟩ := hclip k
  rw [(hX k).2] at hp
  refine step hx h1 hc1 (hj.trans (hv.trans hk.le)) ?_
    (fun u hu => hw k (hb k hk.le) x (1.2*x) u hx (by linarith) hu)
  change secretary (X k) < c + 0.01*x at he'
  linarith [mul_le_mul_of_nonneg_left hp hc0]

end Sharp.PS.CountLimit
