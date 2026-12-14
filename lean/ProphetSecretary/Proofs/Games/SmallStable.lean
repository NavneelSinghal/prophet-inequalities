module

public import ProphetSecretary.Proofs.Games.TrialStable
import Mathlib.Tactic.Linarith

/-! Continuity of survival on a truncated sample even when the withheld
source varies with the game. The sample retains every label clock. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Small
open Game

variable {G : Game} {F : ℕ → Game}

private def bid (G : Game) (w : Sample) (j : ℕ) (e : Event) :=
  G.price {b ∈ {b ∈ G.events w | j = 0 ∨ source b ≠ j} | b.1 < e.1} e

private def pendingAt (G : Game) (w : Sample) (j : ℕ) (e : Event) :=
  {i ∈ G.active | i+1 ≠ source e ∧ (i+1 = j ∨ e.1 ≤ (w.1 i).1)}

private theorem bid_eq (G : Game) (w : Sample) (j : ℕ) (e : Event) :
    bid G w j e = G.v (pendingAt G w j e) (remaining e) :=
  withheld_price _ _ _ _

/-- Beyond the truncation index, withholding a label has no effect on
the truncated continuation value. The uniform error estimate for the
truncated game then gives convergence to the price without withholding. -/
private theorem bid_limit (h : G.Extremal) (w : Sample) (e : Event) :
    Tendsto (fun j => bid G w j e) atTop (𝓝 (bid G w 0 e)) := by
  obtain ⟨B,hb⟩ := h.1.1
  have hr : remaining e ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := ((Cut.error_limit hb).eventually_lt_const hε).exists
  filter_upwards [eventually_gt_atTop k] with j hj
  have he : (Cut.cut G k).v (pendingAt G w j e) (remaining e) =
      (Cut.cut G k).v (pendingAt G w 0 e) (remaining e) := by
    have hh : (Cut.cut G k).active ∩ pendingAt G w j e =
        (Cut.cut G k).active ∩ pendingAt G w 0 e := by
      ext i
      by_cases hi : i < k
      · have hn : i+1 ≠ j := (Nat.succ_le_of_lt hi).trans_lt hj |>.ne
        simp [pendingAt,hn]
      · simp [Cut.cut,hi]
    simp only [v,Game.subset,hh]
  obtain ⟨hl,hu⟩ := Cut.v_estimate hb h.1.2.1 (pendingAt G w j e) hr k
  rw [he] at hl hu
  obtain ⟨hl',hu'⟩ := Cut.v_estimate hb h.1.2.1 (pendingAt G w 0 e) hr k
  rw [Real.dist_eq,bid_eq,bid_eq,abs_lt]
  constructor <;> linarith

private theorem bid_agree (h : G.Extremal) (ha : ∀ n, (F n).active = G.active)
    (hv : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ S : Set ℕ, ∀ s ∈ Icc (0:ℝ) 1,
      |(F n).v S s - G.v S s| < ε)
    (w : Sample) (e : Event)
    (hn : ∀ j, (j = 0 ∨ source e ≠ j) → amount e ≠ bid G w j e) :
    ∀ᶠ n in atTop, ∀ j, (j = 0 ∨ source e ≠ j) →
      (bid (F n) w j e < amount e ↔ bid G w j e < amount e) := by
  have hr : remaining e ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hclose (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ j, |bid (F n) w j e - bid G w j e| < ε := by
    filter_upwards [hv ε hε] with n hh j
    rw [bid_eq,bid_eq]
    simp only [pendingAt,ha]
    exact hh _ _ hr
  have hε := abs_pos.mpr (sub_ne_zero.mpr (hn 0 (.inl rfl)))
  obtain ⟨k,hk⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp (bid_limit h w e)) _ (half_pos hε))
  have hsmall : ∀ᶠ n in atTop, ∀ j ∈ Iio k, (j = 0 ∨ source e ≠ j) →
      (bid (F n) w j e < amount e ↔ bid G w j e < amount e) := by
    apply (finite_Iio k).eventually_all.mpr
    intro j _
    by_cases hj : j = 0 ∨ source e ≠ j
    · have hp := abs_pos.mpr (sub_ne_zero.mpr (hn j hj))
      filter_upwards [hclose _ hp] with n hh _
      have hh' := abs_lt.mp (hh j)
      rcases lt_or_gt_of_ne (hn j hj) with hlo|hhi
      · rw [abs_of_neg (sub_neg.mpr hlo)] at hh'
        exact iff_of_false (by linarith) hlo.not_gt
      · rw [abs_of_pos (sub_pos.mpr hhi)] at hh'
        exact iff_of_true (by linarith) hhi
    · exact .of_forall fun _ h => (hj h).elim
  filter_upwards [hsmall,hclose _ (half_pos hε)] with n hs hh j hj
  rcases lt_or_ge j k with hjk|hjk
  · exact hs j hjk hj
  have h₁ := abs_lt.mp (hh j)
  have h₂ := hk j hjk
  rw [Real.dist_eq,abs_lt] at h₂
  rcases lt_or_gt_of_ne (hn 0 (.inl rfl)) with hlo|hhi
  · rw [abs_of_neg (sub_neg.mpr hlo)] at h₁ h₂
    exact iff_of_false (by linarith) (by linarith)
  · rw [abs_of_pos (sub_pos.mpr hhi)] at h₁ h₂
    exact iff_of_true (by linarith) (by linarith)

private theorem kept {w : Sample} (hw : ∀ k, ∀ p ∈ cloud (w.2 k), p.2 ∈ band k)
    {m : ℕ} {e : Event} (he : e ∈ G.events (Cut.out m w)) (hp : 0 < amount e) :
    e ∈ G.events w ∧ Cut.cutoff m < amount e := by
  rcases he with ⟨i,hi,rfl⟩|⟨p,hp',rfl⟩
  · have hl : i < m := by
      by_contra hn
      simp [Cut.out,Cut.mark,hn,amount] at hp
    have hc : Cut.cutoff m < (w.1 i).2 := by
      by_contra hn
      simp [Cut.out,Cut.mark,hl,Cut.rnd,hn,amount] at hp
    simp only [Cut.out,Cut.mark,hl,ite_true,Cut.rnd,hc,Prod.map_fst,Prod.map_snd,id_eq]
    exact ⟨.inl ⟨i,hi,rfl⟩,hc⟩
  · rw [Cut.stream_out w hw] at hp'
    exact ⟨.inr ⟨p,hp'.1,rfl⟩,hp'.2⟩

/-- Every positive offer retained in a fixed truncation eventually
receives the same decision in both games, uniformly in the source
withheld. Its clock also eventually precedes the trial horizon. -/
theorem stable {j : ℕ → ℕ} {t : ℕ → ℝ} (h : G.Extremal) (hf : ∀ n, (F n).Enlarged)
    (ha : ∀ n, (F n).active = G.active) (hj : ∀ n, (F n).J = G.J)
    (ht : ∀ n, t n ∈ Icc (0:ℝ) 1) (ht1 : Tendsto t atTop (𝓝 1))
    (hv : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ S : Set ℕ, ∀ s ∈ Icc (0:ℝ) 1,
      |(F n).v S s - G.v S s| < ε) (m : ℕ) :
    ∀ᵐ w ∂G.sample, ∀ᶠ n in atTop,
      ((F n).H (j n) (t n) (Cut.out m w) ↔ G.H (j n) 1 (Cut.out m w)) := by
  obtain ⟨B,hb⟩ := h.1.1
  have hn := ae_all_iff.mpr (withheld_no_ties hb h.1.2.1 h.2.1)
  filter_upwards [hn,Cut.cloud_band hb,locally_finite hb] with w hw hc hl
  let u := Cut.out m w
  let E := {e ∈ G.events u | 0 < amount e ∧ e.1 < 1}
  have he : E.Finite := (hl _ (Cut.cutoff_pos m)).subset fun _ he => kept hc he.1 he.2.1
  have heq : ∀ᶠ n in atTop, ∀ e ∈ E, e.1 < t n ∧ ((j n = 0 ∨ source e ≠ j n) →
      (bid (F n) u (j n) e < amount e ↔ bid G u (j n) e < amount e)) := by
    apply he.eventually_all.mpr
    rintro e ⟨he,hp,het⟩
    have hagree := bid_agree h ha hv u e (fun k hk => by
      have hne := hw k e (kept hc he hp).1 hk het
      rw [bid_eq]
      change amount e ≠ bid G w k e at hne
      rw [bid_eq] at hne
      exact hne)
    filter_upwards [ht1.eventually_const_lt het,hagree] with n ht' ha'
    exact ⟨ht',ha' (j n)⟩
  filter_upwards [heq] with n he'
  have hev : (F n).events u = G.events u := by rw [events,events,ha]
  constructor
  · rintro hs e ⟨⟨he,hj'⟩,hp⟩
    by_contra! hlt
    have hpos : 0 < amount e :=
      (mul_nonneg (show 0 ≤ remaining e from le_max_left _ _) h.2.1.le).trans_lt
        ((wait_le_price hb h.1.2.1 _ _).trans_lt hp)
    obtain ⟨ht',hag⟩ := he' e ⟨he,hpos,hlt⟩
    exact ht'.not_ge (hs e ⟨⟨hev.symm ▸ he,hj'⟩,(hag hj').mpr hp⟩)
  · rintro hs e ⟨⟨he,hj'⟩,hp⟩
    by_contra! hlt
    obtain ⟨C,hb'⟩ := (hf n).1
    have hJ : 0 ≤ (F n).J := (hj n).symm ▸ h.2.1.le
    have hpos : 0 < amount e :=
      (mul_nonneg (show 0 ≤ remaining e from le_max_left _ _) hJ).trans_lt
        ((wait_le_price hb' (hf n).2.1 _ _).trans_lt hp)
    have hlt' := hlt.trans_le (ht n).2
    have he'' : e ∈ G.events u := hev ▸ he
    exact hlt'.not_ge (hs e ⟨⟨he'',hj'⟩,(he' e ⟨he'',hpos,hlt'⟩).2 hj' |>.mp hp⟩)

end Sharp.PS.Small
