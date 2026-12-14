module

public import ProphetSecretary.Proofs.Games.CompactGain
public import ProphetSecretary.Proofs.Games.CompactPoolTail
public import ProphetSecretary.Proofs.Games.PoolComparison

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Compact
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

open Flow Pool Cut
variable {Γ : ℕ → Game} {N : Option ℕ}

theorem active_late (h : Limit Γ N F) (m : ℕ) {i : ℕ} (hi : i ∈ (cut F m).active) :
    ∀ᶠ n in atTop, i ∈ (pooled (Γ n) m).active := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp (h.active ▸ hi.1 : i ∈ ⋃ n, (Γ n).active)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact ⟨h.rows.increasing hn hk,hi.2⟩

theorem label_gain_eventually (h : Limit Γ N F) (hc : c < 1) (m : ℕ) {i : ℕ}
    (hi : i ∈ (cut F m).active) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v ≥ 0, gain ((cut F m).law i) v ≤ gain ((pooled (Γ n) m).law i) v + ε := by
  let μ := (cut F m).law i
  let σ n := if i ∈ (pooled (Γ n) m).active then (pooled (Γ n) m).law i else μ
  have hc' := (Cut.bounded (Game.Prize.widen h.bounded hc.le) m).2.2.1 i hi
  have hσ (n : ℕ) : Offer (σ n) ∧ ∀ᵐ x ∂σ n, x ≤ 1 := by
    unfold σ
    split
    next ht => exact ((many (h.rows.regular n) (h.rows.finite n) m).1.1.2.2.1 i ht)
    exact hc'
  have : IsProbabilityMeasure μ := hc'.1.1
  have : ∀ n, IsFiniteMeasure (σ n) := fun n => by
    have := (hσ n).1.1
    infer_instance
  have hl : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ∃ y : ℝ, μ.real (Ioi x) ≤ y ∧
      Tendsto (fun n => (σ n).real (Ioi x)) atTop (𝓝 y) := by
    filter_upwards [label_tail h m hi] with x hx
    obtain ⟨y,hy,ht⟩ := hx
    refine ⟨y,hy,ht.congr' ?_⟩
    filter_upwards [active_late h m hi] with n hn
    simp [σ,hn]
  filter_upwards [gain_eventually (μ:=μ) hc'.2 (fun n => (hσ n).2) hl he,
    active_late h m hi] with n hn ht
  simpa only [σ,ite_eq_left ht] using hn

theorem full (G : Game) : G.v G.active 1 = G.V := by simp [v,Game.subset]

theorem cut_le (h : Limit Γ N F) (hc : c < 1) (m : ℕ) : (cut F m).V ≤ c := by
  let S := (Cut.finite F m).toFinset
  have hS : (S : Set ℕ) = (cut F m).active := (Cut.finite F m).coe_toFinset
  have hb : regular (cut F m) 1 :=
    ⟨Cut.bounded (Game.Prize.widen h.bounded hc.le) m,h.enlarged.2.1,
      (sub_pos.mpr hc).trans_le h.price.1,Cut.positive (Game.Prize.widen h.bounded hc.le) m⟩
  have hp := fun n => many (h.rows.regular n) (h.rows.finite n) m
  have : IsFiniteMeasure (cut F m).ν := ⟨hb.2.2.2.1⟩
  have : ∀ n, IsFiniteMeasure (pooled (Γ n) m).ν := fun n => ⟨(hp n).1.2.2.2.1⟩
  obtain ⟨z,hz,hz'⟩ := h.rows.bound
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ / (S.card+2:ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have hs := gain_eventually (hb.2.2.2.2.mono fun _ hx => hx.2)
    (fun n => (hp n).1.2.2.2.2.mono fun _ hx => hx.2) (stream_tail h m) he
  have hl : ∀ᶠ n in atTop, ∀ i ∈ S, i ∈ (pooled (Γ n) m).active ∧
      ∀ v ≥ 0, gain ((cut F m).law i) v ≤ gain ((pooled (Γ n) m).law i) v + ε := by
    refine (eventually_all_finset S).mpr fun i hi => ?_
    have hi' := hS.subset hi
    exact (active_late h m hi').and (label_gain_eventually h hc m hi' he)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (hz.add_const δ)
  filter_upwards [hs,hl,h.running.eventually_const_lt (sub_lt_self _ he)] with n hn hl' hj
  have ht : (S : Set ℕ) ⊆ (pooled (Γ n) m).active := fun i hi => (hl' i hi).1
  have hj' : (cut F m).J ≤ (pooled (Γ n) m).J + ε := (sub_lt_iff_lt_add.mp hj).le
  have hw := compare_continuation hb (hp n).1 he hj' hn (fun i hi => (hl' i hi).2)
    hS.subset ht 1 ⟨zero_lt_one,le_rfl⟩
  have hu := v_mono (hp n).1.1 (right_mem_Icc.mpr zero_le_one) ht
  rw [full] at hu
  have hd : (S.card+2*1:ℝ)*ε = δ := by
    rw [mul_one]; exact mul_div_cancel₀ _ (by positivity)
  rw [hd,continuation,hS,full] at hw
  exact hw.trans (add_le_add (hu.trans ((hp n).2.trans (hz' n).2.1)) le_rfl)


theorem online_value (h : Limit Γ N F) (hc : c < 1) : F.V ≤ c :=
  le_of_tendsto (Cut.V_tends h.bounded h.enlarged.2.1) (.of_forall (cut_le h hc))

end Sharp.PS.Compact
