module

public import ProphetSecretary.Proofs.Games.CutTime

/-! On each initial interval, only finitely many observations can beat
the reward for waiting. All their decisions stabilize in the rounded games. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Cut
open Game
variable {G : Game} {B : ℝ}

def priceAt (G : Game) (w : Sample) (e : Event) :=
  G.price {b ∈ G.events w | b.1 < e.1} e

theorem price_tendsto (h : G.bounded B) (hb : G.bonus = 0) (w : Sample) (e : Event) :
    Tendsto (fun m => priceAt (cut G m) (out m w) e) atTop (𝓝 (priceAt G w e)) := by
  let S := {i ∈ G.active | i+1 ≠ source e ∧ e.1 ≤ (w.1 i).1}
  have he (m : ℕ) : priceAt (cut G m) (out m w) e = (cut G m).v S (remaining e) := by
    rw [priceAt,price_eq_trial,trialPrice]
    have ha : (cut G m).active ∩
        {i ∈ (cut G m).active | i+1 ≠ source e ∧ e.1 ≤ ((out m w).1 i).1} =
        (cut G m).active ∩ S := by
      ext i
      simp only [mem_inter_iff,mem_ofPred_eq,cut,out,Prod.map_fst,id_eq,S]
      tauto
    simp only [v,Game.subset,ha,remaining]
  simp_rw [he]
  rw [priceAt,price_eq_trial]
  exact (uniform_v h hb S).tendsto_at (show remaining e ∈ Icc (0:ℝ) 1 from
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)

theorem eventually_present {w : Sample} (hw : ∀ k, ∀ p ∈ cloud (w.2 k), p.2 ∈ band k)
    {e : Event} (he : e ∈ G.events w) (hp : 0 < amount e) :
    ∀ᶠ m in atTop, e ∈ (cut G m).events (out m w) := by
  have hc := cutoff_tendsto.eventually_lt_const hp
  rcases he with ⟨i,hi,rfl⟩|⟨p,hp',rfl⟩
  · filter_upwards [hc,eventually_gt_atTop i] with m hcut hi'
    change cutoff m < (w.1 i).2 at hcut
    exact Or.inl ⟨i,⟨hi,hi'⟩,by simp [out,mark,hi',rnd,hcut]⟩
  · filter_upwards [hc] with m hcut
    exact Or.inr ⟨p,by rw [stream_out w hw];exact ⟨hp',hcut⟩,rfl⟩

theorem positive_present {w : Sample} (hw : ∀ k, ∀ p ∈ cloud (w.2 k), p.2 ∈ band k)
    {e : Event} {m : ℕ} (he : e ∈ (cut G m).events (out m w)) (hp : 0 < amount e) :
    e ∈ G.events w := by
  rcases he with ⟨i,hi,rfl⟩|⟨p,hp',rfl⟩
  · have hl : i < m := hi.2
    have hc : cutoff m < (w.1 i).2 := by
      by_contra hn
      simp [out,mark,hl,rnd,hn,amount] at hp
    exact Or.inl ⟨i,hi.1,by simp [out,mark,hl,rnd,hc]⟩
  · rw [stream_out w hw] at hp'
    exact Or.inr ⟨p,hp'.1,rfl⟩

def accepted (G : Game) (w : Sample) := eligible G.optimal 0 (G.events w)

theorem agree (h : G.bounded B) (hb : G.bonus = 0) {w : Sample}
    (hw : ∀ k, ∀ p ∈ cloud (w.2 k), p.2 ∈ band k)
    (hf : ∀ x : ℝ, 0 < x → {e ∈ G.events w | x < amount e}.Finite)
    (hn : ∀ e ∈ G.events w, amount e ≠ priceAt G w e)
    {x : ℝ} (hx : 0 < x) :
    ∀ᶠ m in atTop, ∀ e ∈ G.events w, x < amount e →
      (e ∈ accepted (cut G m) (out m w) ↔ e ∈ accepted G w) := by
  suffices hh : ∀ᶠ m in atTop, ∀ e ∈ {e ∈ G.events w | x < amount e},
      (e ∈ accepted (cut G m) (out m w) ↔ e ∈ accepted G w) from
    hh.mono fun _ hm e he hxe => hm e ⟨he,hxe⟩
  apply (hf x hx).eventually_all.mpr
  rintro e ⟨he,hxe⟩
  have ht := price_tendsto h hb w e
  have hm := eventually_present hw he (hx.trans hxe)
  change ∀ᶠ m in atTop, (e ∈ (cut G m).events (out m w) ∧
    priceAt (cut G m) (out m w) e < amount e) ↔ e ∈ G.events w ∧ priceAt G w e < amount e
  rcases lt_or_gt_of_ne (hn e he) with hl|hl
  · filter_upwards [ht.eventually_const_lt hl] with m hlt
    simp [hl.not_gt,hlt.not_gt]
  · filter_upwards [hm,ht.eventually_lt_const hl] with m hmem hlt
    simp [he,hl,hmem,hlt]


theorem above_wait (h : G.bounded B) (hb : G.bonus = 0)
    {w : Sample} {t : ℝ} (ht : 0 ≤ t) {e : Event}
    (he : e ∈ accepted G w) (het : e.1 ≤ t) : (1-t)*G.J < amount e := by
  have hr : 1-t ≤ remaining e := le_max_of_le_right
    (le_min (sub_le_self 1 ht) (sub_le_sub_left het _))
  exact (mul_le_mul_of_nonneg_right hr h.2.1).trans_lt
    ((wait_le_price h hb {b ∈ G.events w | b.1 < e.1} e).trans_lt he.2)

theorem agree_before (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J)
    (hn : ∀ᵐ w ∂G.sample, ∀ e ∈ G.events w, amount e ≠ priceAt G w e)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ∀ᵐ w ∂G.sample, ∀ᶠ m in atTop,
      {e ∈ accepted (cut G m) (out m w) | e.1 ≤ t} = {e ∈ accepted G w | e.1 ≤ t} := by
  have hx := mul_pos (sub_pos.mpr ht.2) hJ
  filter_upwards [cloud_band h,locally_finite h,hn] with w hw hf hn'
  filter_upwards [agree h hb hw hf hn' (half_pos hx)] with m hm
  ext e
  constructor
  · rintro ⟨he,het⟩
    have hu := (half_lt_self hx).trans (above_wait (bounded h m) hb ht.1.le he het)
    exact ⟨(hm e (positive_present hw he.1 ((half_pos hx).trans hu)) hu).mp he,het⟩
  · rintro ⟨he,het⟩
    exact ⟨(hm e he.1 ((half_lt_self hx).trans (above_wait h hb ht.1.le he het))).mpr he,het⟩

end Sharp.PS.Cut
