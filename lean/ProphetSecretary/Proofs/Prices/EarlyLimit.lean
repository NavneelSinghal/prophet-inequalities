module

public import ProphetSecretary.Proofs.Prices.EarlyFinite
public import ProphetSecretary.Proofs.Prices.EarlyCostRate
public import ProphetSecretary.Proofs.Games.TrialPayLimit
public import ProphetSecretary.Proofs.Games.TrialFee

/-! Passage to the original game. Once the cutoff falls below d the
distinguished law, all retained ordinary laws and the stream are unchanged.
The omitted labels only decrease the total cost of counting offers. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Early
open Game PS PS.Flow Area
variable {G : Game} {E : Normal} {B b p q : ℝ} {f : ℝ → ℝ → ℝ} {m : ℕ}

theorem regular_game (h : E.valid) : regular E.G E.G.V :=
  ⟨bound h,h.1.1.2.1,h.1.2.1,(First.stream_pos (Cutoff.unit h)).1,
    (Cutoff.marks h).and (show ∀ᵐ y ∂E.G.ν, y ≤ E.G.V from
      (bound h).2.2.2.1.mono fun _ hy => hy.2) |>.mono
      fun _ hy => ⟨(d_pos h).trans_le hy.1,hy.2⟩⟩

private theorem law_cut (h : E.valid) (hm : Cut.cutoff m < E.d)
    {i : ℕ} (hi : i ∈ E.G.active) :
    (Cut.cut E.G m).law i = E.G.law i := by
  apply Eq.trans _ (Measure.map_id (μ := E.G.law i))
  refine Measure.map_congr ?_
  have hi' : ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y := by
    by_cases hz : i = 0
    · subst i
      exact (D_ge h).mono fun _ hy => Or.inr hy
    exact (Cutoff.labels h i ⟨hi,fun hh => hz (Nat.succ.inj hh)⟩).2
  filter_upwards [hi'] with y hy
  rcases hy with rfl|hy
  · simp [Cut.rnd]
  · exact ite_eq_left (hm.trans_le hy)

private theorem intensity_cut (h : E.valid) (hm : Cut.cutoff m < E.d) :
    ((Cut.cut E.G m).without 1).intensity ≤ E.ordinary.intensity := by
  let A := ((Cut.cut E.G m).without 1).active
  have ha : A ⊆ E.ordinary.active := fun _ hi => ⟨hi.1.1,hi.2⟩
  apply le_trans _ (intensity_active_subset E.ordinary ha)
  have he : (Cut.cut E.G m).ν = E.G.ν :=
    Measure.restrict_eq_self_of_ae_mem ((Cutoff.marks h).mono fun _ hy => hm.trans_le hy)
  refine add_le_add he.le ?_
  exact le_of_eq (congrArg Measure.sum (funext fun i => by
    change (if i ∈ A then ((Cut.cut E.G m).law i).restrict (Ioi 0) else 0) =
      (if i ∈ A then (E.G.law i).restrict (Ioi 0) else 0)
    split_ifs with hi
    · rw [law_cut h hm hi.1.1]
    · rfl))

private theorem cost_cut (h : E.valid) (hm : Cut.cutoff m < E.d)
    (hf : Smooth f) : cost (Cut.cut E.G m) f ≤ cost E.G f := by
  have := intensity_finite h
  have hn := (intensity_range h).mono fun _ hy => (d_pos h).le.trans hy.1
  refine integral_mono_measure (intensity_cut h hm) ?_ (Count.swap hf hn).1
  filter_upwards [hn] with y hy
  exact intervalIntegral.integral_nonneg zero_le_one fun s hs =>
    mul_nonneg hs.1 (hf.nn s hs y hy)

private def clamp (B : ℝ) (g : ℝ → ℝ) (x : ℝ) := g (max 0 (min (B+1) x))

private theorem pay_clamp (hg : regular G B) (hJ : G.J = 1) (g : ℝ → ℝ) :
    Trial.pay G G G 1 (clamp B g) = Trial.pay G G G 1 g := by
  refine integral_congr_ae (.of_forall fun w => integral_congr_ae ?_)
  filter_upwards [show ∀ᵐ t ∂uniform, t ∈ Ioc (0:ℝ) 1 from
    ae_restrict_mem measurableSet_Ioc] with t ht
  have he : G.W 1 t w ∈ Icc 0 (B+1) :=
    continuation_mem hg hJ _ ⟨sub_nonneg.mpr ht.2,sub_le_self 1 ht.1.le⟩
  simp only [clamp,min_eq_right he.2,max_eq_right he.1]

private theorem clamp_bdd (hB : 0 ≤ B) {g : ℝ → ℝ} (hc : Continuous g) :
    ∃ K : ℝ, ∀ x ≥ 0, |clamp B g x| ≤ K := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc 0 (B+1)))
  exact ⟨K,fun x _ => by
    rw [← norm_eq_abs]
    exact hK _ ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩⟩

private theorem clamp_cont (B : ℝ) {g : ℝ → ℝ} (hc : Continuous g) :
    Continuous (clamp B g) := hc.comp (continuous_const.max (continuous_const.min continuous_id))

theorem pay_sub (hg : regular G B) (hJ : G.J = 1) {g k : ℝ → ℝ}
    (hc : Continuous g) (hd : Continuous k) :
    Trial.pay G G G 1 (fun x => g x - k x) = Trial.pay G G G 1 g - Trial.pay G G G 1 k := by
  obtain ⟨_,hu⟩ := clamp_bdd hg.1.1 hc
  obtain ⟨_,hv⟩ := clamp_bdd hg.1.1 hd
  rw [← pay_clamp hg hJ,← pay_clamp hg hJ g,← pay_clamp hg hJ k]
  exact Trial.pay_sub hg.1 hg.1 hg.2.1 hg.1 hg.2.1 1
    (clamp_cont B hc) (clamp_cont B hd) hu hv

private theorem pay_limit (hg : regular G B) (hJ : G.J = 1) {g : ℝ → ℝ}
    (hc : Continuous g) :
    Tendsto (fun m => let F := Cut.cut G m; Trial.pay F F F 1 g) atTop
      (𝓝 (Trial.pay G G G 1 g)) := by
  obtain ⟨_,hu⟩ := clamp_bdd hg.1.1 hc
  have ht := clamp_cont B hc
  have hcut (m : ℕ) : regular (Cut.cut G m) B :=
    ⟨Cut.bounded hg.1 m,hg.2.1,hg.2.2.1,Cut.positive hg.1 m⟩
  rw [← pay_clamp hg hJ]
  refine (Trial.pay_cut (gn := fun _ => clamp B g) hg.1 1 hg.1 hg.2.1 hg.2.2.1 rfl
    hg.1 hg.2.1 ht (fun _ => ht) (fun _ => hu) ?_).congr fun m => pay_clamp (hcut m) hJ g
  exact fun x _ _ _ hx => (ht.tendsto x).comp hx

theorem smooth_bound (h : E.valid) (hf : Smooth f)
    (hl : Covers f b (∫ y, y ∂E.D) p q) :
    p + q*(b+1/2-E.G.V) - cost E.G f ≤ Trial.pay E.G E.G E.G 1 (proposal E.D b p q) := by
  have ho : Offer E.D := ((bound h).2.2.1 0 (active h)).1
  have := ho.1
  have hu := pay_limit (regular_game h) h.2.1 (proposal_cont ho.2.2 b p q)
  have hv := Cut.V_tends (bound h) h.1.1.2.1
  refine le_of_tendsto_of_tendsto (((hv.const_sub (b+1/2)).const_mul q).const_add p
    |>.sub_const (cost E.G f)) hu ?_
  filter_upwards [eventually_gt_atTop 0,Cut.cutoff_tendsto.eventually (gt_mem_nhds (d_pos h))]
    with m hm hd
  have hg : regular (Cut.cut E.G m) E.G.V :=
    ⟨Cut.bounded (bound h) m,h.1.1.2.1,h.1.2.1,Cut.positive (bound h) m⟩
  have hi : 0 ∈ (Cut.cut E.G m).active := ⟨active h,hm⟩
  have he : (Cut.cut E.G m).law 0 = E.D := law_cut h hd (active h)
  have hm' := finite hg h.2.1 hi (Cut.finite _ _) hf (b:=b) (p:=p) (q:=q) (by rwa [he])
  rw [he] at hm'
  exact (sub_le_sub_left (cost_cut h hd hf) _).trans hm'

end Sharp.Prices.Early
