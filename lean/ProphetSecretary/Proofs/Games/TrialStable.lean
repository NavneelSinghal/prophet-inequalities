module

public import ProphetSecretary.Proofs.Games.TrialMeas
public import ProphetSecretary.Proofs.Games.Slope
public import ProphetSecretary.Proofs.Games.TrialCross

/-! Stability of the trial survival event under changes of continuation values. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.Game
open PS

variable {G : Game} {B : ℝ} {F : ℕ → Game} {K : ℕ → ℝ}

private def trialThreshold (G : Game) (w : Sample) (j : ℕ) (e : Event) :=
  G.price {b ∈ {b ∈ G.events w | j = 0 ∨ source b ≠ j} | b.1 < e.1} e

private theorem later_clock (h : G.bounded B) (i : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 1)
    {P : ℝ × ℝ → Prop} (hp : ∀ᵐ p ∂G.clocks i, P p) :
    ∃ p, t < p.1 ∧ P p := by
  let μ := if i ∈ G.active then G.law i else Measure.dirac 0
  have : IsProbabilityMeasure μ := by
    unfold μ
    split
    next hi => exact (h.2.2.1 i hi).1.1
    next => infer_instance
  by_contra! hn
  have hz : (uniform.prod μ) (Ioc t 1 ×ˢ univ) = 0 :=
    measure_mono_null (fun p hmem => hn p hmem.1.1) (ae_iff.mp hp)
  rw [Measure.prod_prod,measure_univ,mul_one,uniform,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_left ht.1.le),Real.volume_Ioc] at hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht.2)).ne' hz

/-- A fresh clock later than the rival's arrival reproduces exactly the trial history. -/
private theorem trial_no_ties {D : Game} {L : ℝ} (hd : D.bounded L) (ha : G.active = D.active)
    (hn : ∀ᵐ w ∂D.sample, ∀ e ∈ G.events w, amount e ≠ Cut.priceAt G w e) (j : ℕ) :
    ∀ᵐ w ∂D.sample, ∀ e ∈ G.events w, (j = 0 ∨ source e ≠ j) → e.1 < 1 →
      amount e ≠ trialThreshold G w j e := by
  cases j with
  | zero =>
    filter_upwards [hn] with w hw e he _ _
    simpa [trialThreshold,Cut.priceAt] using hw e he
  | succ i =>
    have := sample_prob hd
    have := clocks_prob hd i
    have mp := (refresh_map hd i).comp (Slots.swap_mp D.sample (D.clocks i))
    filter_upwards [Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae hn),
      times_ae hd] with w hw htime e he hj ht
    have hE : G.events w = D.events w := by rw [events,events,ha]
    obtain ⟨p,hp,hgood⟩ := later_clock hd i ⟨(htime e (hE ▸ he)).1,ht⟩ hw
    have hmem : e ∈ G.events (refresh i p w) := by
      rcases he with ⟨k,hk,rfl⟩|⟨q,hq,rfl⟩
      · have hk' : k ≠ i := by rintro rfl; simp [source] at hj
        exact Or.inl ⟨k,hk,by simp [refresh,hk']⟩
      · exact Or.inr ⟨q,hq,rfl⟩
    have hn : amount e ≠ Cut.priceAt G (refresh i p w) e := hgood e hmem
    have heq : trialThreshold G w (i+1) e = Cut.priceAt G (refresh i p w) e := by
      rw [trialThreshold,withheld_price,Cut.priceAt,price_eq_trial,trialPrice]
      congr 1
      ext k
      by_cases hk : k = i
      · subst k
        simp [refresh,hp.le]
        tauto
      · simp [refresh,hk]
    rwa [heq]

private theorem threshold_tendsto (j : ℕ) {w : Sample} {W : ℕ → Sample}
    (ha : ∀ n, (F n).active ⊆ G.active) (hc : ∀ n i, ((W n).1 i).1 = (w.1 i).1)
    (hv : ∀ S ⊆ G.active, ∀ s ∈ Icc (0:ℝ) 1,
      Tendsto (fun n => (F n).v S s) atTop (𝓝 (G.v S s))) (e : Event) :
    Tendsto (fun n => trialThreshold (F n) (W n) j e) atTop
      (𝓝 (trialThreshold G w j e)) := by
  let S := {i ∈ G.active | i+1 ≠ source e ∧ (i+1 = j ∨ e.1 ≤ (w.1 i).1)}
  have he (n : ℕ) : trialThreshold (F n) (W n) j e = (F n).v S (remaining e) := by
    rw [trialThreshold,withheld_price]
    have hs : (F n).active ∩
        {i ∈ (F n).active | i+1 ≠ source e ∧ (i+1 = j ∨ e.1 ≤ ((W n).1 i).1)} =
        (F n).active ∩ S := by
      ext i
      simp only [mem_inter_iff,mem_ofPred_eq,hc,S]
      exact ⟨fun h => ⟨h.1,ha n h.1,h.2.2⟩,fun h => ⟨h.1,h.1,h.2.2⟩⟩
    simp only [v,Game.subset,hs]
  simp_rw [he]
  rw [trialThreshold,withheld_price]
  exact hv S (fun _ hi => hi.1) (remaining e)
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private theorem threshold_lower (h : G.bounded B) (hb : G.bonus = 0)
    {t : ℝ} (ht : 0 ≤ t) (w : Sample) (j : ℕ) {e : Event} (he : e.1 < t) :
    (1-t)*G.J ≤ trialThreshold G w j e := by
  have hr : 1-t ≤ remaining e := le_max_of_le_right
    (le_min (sub_le_self 1 ht) (sub_le_sub_left he.le _))
  exact (mul_le_mul_of_nonneg_right hr h.2.1).trans (wait_le_price h hb _ _)

private theorem stable_aux (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J) (j : ℕ)
    (hf : ∀ n, (F n).bounded (K n)) (hfb : ∀ n, (F n).bonus = 0)
    (hfj : ∀ n, (F n).J = G.J) (ha : ∀ n, (F n).active ⊆ G.active)
    (hv : ∀ S ⊆ G.active, ∀ s ∈ Icc (0:ℝ) 1,
      Tendsto (fun n => (F n).v S s) atTop (𝓝 (G.v S s)))
    {w : Sample} {W : ℕ → Sample}
    (hc : ∀ n i, ((W n).1 i).1 = (w.1 i).1)
    (hm : ∀ n, ∀ e ∈ (F n).events (W n), 0 < amount e → e ∈ G.events w)
    (hp : ∀ e ∈ G.events w, 0 < amount e → ∀ᶠ n in atTop, e ∈ (F n).events (W n))
    (hl : ∀ x : ℝ, 0 < x → {e ∈ G.events w | x < amount e}.Finite)
    (hn : ∀ e ∈ G.events w, (j = 0 ∨ source e ≠ j) → e.1 < 1 →
      amount e ≠ trialThreshold G w j e) :
    ∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ n in atTop, ((F n).H j t (W n) ↔ G.H j t w) := by
  intro t ht
  let x := (1-t)*G.J
  have hx : 0 < x := mul_pos (sub_pos.mpr ht.2) hJ
  let E := {e ∈ {e ∈ G.events w | x < amount e} | (j = 0 ∨ source e ≠ j) ∧ e.1 < t}
  have hE : E.Finite := (hl x hx).subset (fun _ he => he.1)
  have heq : ∀ᶠ n in atTop, ∀ e ∈ E, e ∈ (F n).events (W n) ∧
      (trialThreshold (F n) (W n) j e < amount e ↔ trialThreshold G w j e < amount e) := by
    apply hE.eventually_all.mpr
    rintro e ⟨⟨he,hx'⟩,hj,het⟩
    have hu := threshold_tendsto j ha hc hv e
    have hmem := hp e he (hx.trans hx')
    rcases lt_or_gt_of_ne (hn e he hj (het.trans ht.2)) with hlo|hhi
    · filter_upwards [hmem,hu.eventually_const_lt hlo] with n he' hlt
      exact ⟨he',iff_of_false hlt.not_gt hlo.not_gt⟩
    · filter_upwards [hmem,hu.eventually_lt_const hhi] with n he' hlt
      exact ⟨he',iff_of_true hlt hhi⟩
  filter_upwards [heq] with n hagree
  constructor
  · rintro hsurv e ⟨⟨he,hj⟩,hlt⟩
    by_contra! het
    have hx' : x < amount e := (threshold_lower h hb ht.1.le w j het).trans_lt hlt
    obtain ⟨he',hu⟩ := hagree e ⟨⟨he,hx'⟩,hj,het⟩
    exact het.not_ge (hsurv e ⟨⟨he',hj⟩,hu.mpr hlt⟩)
  · rintro hsurv e ⟨⟨he,hj⟩,hlt⟩
    by_contra! het
    have hx' := (threshold_lower (hf n) (hfb n) ht.1.le (W n) j het).trans_lt hlt
    rw [hfj] at hx'
    have he' := hm n e he (hx.trans hx')
    have hu := (hagree e ⟨⟨he',hx'⟩,hj,het⟩).2
    exact het.not_ge (hsurv e ⟨⟨he',hj⟩,hu.mp hlt⟩)

theorem H_stable (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J) (j : ℕ)
    (hf : ∀ n, (F n).bounded (K n)) (hfb : ∀ n, (F n).bonus = 0)
    (hfj : ∀ n, (F n).J = G.J) (ha : ∀ n, (F n).active = G.active)
    (hv : ∀ S ⊆ G.active, ∀ s ∈ Icc (0:ℝ) 1,
      Tendsto (fun n => (F n).v S s) atTop (𝓝 (G.v S s))) :
    ∀ᵐ w ∂G.sample, ∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ n in atTop, ((F n).H j t w ↔ G.H j t w) := by
  filter_upwards [locally_finite h,trial_no_ties h rfl (Time.no_ties h hJ hb) j] with w hl hn
  have he (n : ℕ) : (F n).events w = G.events w := by rw [events,events,ha]
  refine stable_aux h hb hJ j hf hfb hfj (fun n => (ha n).subset) hv
    (W := fun _ => w) (fun _ _ => rfl) ?_ ?_ hl hn
  · intro n e hm _
    rwa [he] at hm
  · intro e hm _
    exact .of_forall fun n => (he n).symm ▸ hm

theorem H_stable_cut_cross {D : Game} {L : ℝ} (hd : D.bounded L) (had : G.active = D.active)
    (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J) (j : ℕ)
    (hf : ∀ n, (F n).bounded (K n)) (hfb : ∀ n, (F n).bonus = 0)
    (hfj : ∀ n, (F n).J = G.J) (ha : ∀ n, (F n).active = G.active)
    (hv : ∀ S ⊆ G.active, ∀ s ∈ Icc (0:ℝ) 1,
      Tendsto (fun n => (Cut.cut (F n) n).v S s) atTop (𝓝 (G.v S s))) :
    ∀ᵐ w ∂D.sample, ∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ n in atTop,
      ((Cut.cut (F n) n).H j t (Cut.out n w) ↔ G.H j t w) := by
  filter_upwards [locally_finite hd,trial_no_ties hd had (no_ties_cross hd h hb hJ had) j,
    Cut.cloud_band hd] with w hl hn hw
  rw [← show G.events w = D.events w by rw [events,events,had]] at hl
  have he (n : ℕ) : (Cut.cut (F n) n).events (Cut.out n w) =
      (Cut.cut G n).events (Cut.out n w) := by simp only [events,Cut.cut,ha]
  refine stable_aux h hb hJ j (F := fun n => Cut.cut (F n) n) (K := K)
    (fun n => Cut.bounded (hf n) n) hfb hfj (fun n _ hi => (ha n).subset hi.1) hv
    (W := fun n => Cut.out n w) (fun _ _ => rfl) ?_ ?_ hl hn
  · intro n e hm hp
    rw [he] at hm
    exact Cut.positive_present hw hm hp
  · intro e hm hp
    simp_rw [he]
    exact Cut.eventually_present hw hm hp

theorem H_stable_cut (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J) (j : ℕ)
    (hf : ∀ n, (F n).bounded (K n)) (hfb : ∀ n, (F n).bonus = 0)
    (hfj : ∀ n, (F n).J = G.J) (ha : ∀ n, (F n).active = G.active)
    (hv : ∀ S ⊆ G.active, ∀ s ∈ Icc (0:ℝ) 1,
      Tendsto (fun n => (Cut.cut (F n) n).v S s) atTop (𝓝 (G.v S s))) :
    ∀ᵐ w ∂G.sample, ∀ t ∈ Ioo (0:ℝ) 1, ∀ᶠ n in atTop,
      ((Cut.cut (F n) n).H j t (Cut.out n w) ↔ G.H j t w) :=
  H_stable_cut_cross h rfl h hb hJ j hf hfb hfj ha hv

theorem withheld_no_ties (h : G.bounded B) (hb : G.bonus = 0) (hJ : 0 < G.J) (j : ℕ) :
    ∀ᵐ w ∂G.sample, ∀ e ∈ G.events w, (j = 0 ∨ source e ≠ j) → e.1 < 1 →
      amount e ≠ G.price {b ∈ {b ∈ G.events w | j = 0 ∨ source b ≠ j} | b.1 < e.1} e :=
  trial_no_ties h rfl (Time.no_ties h hJ hb) j

end Sharp.Game
