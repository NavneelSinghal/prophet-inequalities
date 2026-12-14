module

public import ProphetSecretary.Proofs.Prices.CrossingsData
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Upper slope in ran.tex:436–459. During the final fraction of the
horizon all positive offers are eligible. On an interval of length u
the probability of at least one such label is at least u times the
full-horizon probability, by the product formula for the clocks. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Crossings
open Game PS Flow Movement
variable {G : Game} {A S T : Finset ℕ} {a B x y s t q r : ℝ}

private theorem survival_line (h : G.bounded B) (hS : (S : Set ℕ) ⊆ G.active)
    (ht : t ∈ Icc (0:ℝ) 1) :
    surv G S t ≤ 1 - (1-Q G S)*t := by
  induction S using Finset.induction_on with
  | empty => simp [surv,Q]
  | @insert i S hi ih =>
    have hS' : (S : Set ℕ) ⊆ G.active := fun k hk => hS (Finset.mem_insert_of_mem hk)
    have hp (k) (hk : k ∈ insert i S) : success G k ≤ 1 := by
      have := (h.2.2.1 k (hS hk)).1.1
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hh := hp i (Finset.mem_insert_self _ _)
    have hl := sub_nonneg.mpr ((mul_le_of_le_one_left
      (show 0 ≤ success G i from measureReal_nonneg) ht.2).trans hh)
    have hq : Q G S ≤ 1 := by
      have hu := Finset.prod_le_prod₀ (s := S) (f := fun k => 1-success G k)
        (g := fun _ => (1:ℝ)) (fun k hk => sub_nonneg.mpr (hp k (Finset.mem_insert_of_mem hk)))
        (fun _ _ => sub_le_self _ measureReal_nonneg)
      simpa only [Q,Finset.prod_const_one] using hu
    have he := mul_nonneg (mul_nonneg (show 0 ≤ success G i from measureReal_nonneg)
      (sub_nonneg.mpr hq)) (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    unfold surv Q at *
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    linarith only [mul_le_mul_of_nonneg_left (ih hS') hl,he]

private theorem no_success (h : G.bounded B) (ha : (S : Set ℕ) = G.active)
    (hs : 0 ≤ s) (ht : t ∈ Icc s 1) :
    G.sample.real {w | ∀ i ∈ S, (w.1 i).1 ∈ Ioo s t → (w.1 i).2 ∉ Ioi 0} =
      surv G S (t-s) := by
  have := clocks_prob h
  have := batches_prob h
  let A := Ioo s t ×ˢ Ioi (0:ℝ)
  have hm : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioi
  have he : {w : Sample | ∀ i ∈ S, (w.1 i).1 ∈ Ioo s t → (w.1 i).2 ∉ Ioi 0} =
      Prod.fst ⁻¹' (S : Set ℕ).pi (fun _ => Aᶜ) := by
    ext w
    simp [A,Set.mem_pi]
  have mp : MeasurePreserving Prod.fst G.sample (Measure.infinitePi G.clocks) :=
    measurePreserving_fst
  rw [he,mp.measureReal_preimage (MeasurableSet.pi S.countable_toSet
    (fun _ _ => hm.compl)).nullMeasurableSet,measureReal_def,Measure.infinitePi_pi _
      (fun _ _ => hm.compl),ENNReal.toReal_prod]
  have ht' : uniform.real (Ioo s t) = t-s := by
    rw [uniform,measureReal_restrict_apply measurableSet_Ioo,inter_eq_left.mpr
      (show Ioo s t ⊆ Ioc (0:ℝ) 1 from fun _ hu => ⟨hs.trans_lt hu.1,hu.2.le.trans ht.2⟩),
      Real.volume_real_Ioo_of_le ht.1]
  apply Finset.prod_congr rfl
  intro i hi
  have hi' : i ∈ G.active := ha ▸ hi
  have := (h.2.2.1 i hi').1.1
  change (G.clocks i).real Aᶜ = _
  rw [measureReal_compl hm,probReal_univ,clocks,ite_eq_left hi',show A = _ from rfl,
    measureReal_prod_prod,ht']
  rfl

private theorem survival_bound (h : G.bounded B) (ha : (S : Set ℕ) = G.active)
    {p : Policy} (hp : G.Legal p) (hs : 0 ≤ s) (ht : t ∈ Icc s 1)
    (he : ∀ᵐ z ∂uniform.prod G.sample, ∀ e ∈ G.events z.2, s < e.1 → 0 < amount e →
      e ∈ eligible p z.1 (G.events z.2)) :
    (uniform.prod G.sample).real {z | t ≤ elapsed (G.play p z)} ≤
      1 - (1-Q G S)*(t-s) := by
  have := sample_prob h
  have hm := measurePreserving_snd (μ := uniform) (ν := G.sample)
  have hsub : t-s ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ht.1,(sub_le_self t hs).trans ht.2⟩
  let A := {w : Sample | ∀ i ∈ S, (w.1 i).1 ∈ Ioo s t → (w.1 i).2 ∉ Ioi 0}
  refine le_trans ?_ (survival_line h ha.subset hsub)
  rw [← no_success h ha hs ht]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (le_trans (measure_mono_ae ?_)
    (hm.measure_preimage_le A))
  filter_upwards [he,hp.2.2,hm.quasiMeasurePreserving.ae (times_distinct h)]
    with z he' hf hi hz i hi' ht' hx
  let e : Event := ((z.2.1 i).1,i+1,(z.2.1 i).2)
  have hm' : e ∈ eligible p z.1 (G.events z.2) :=
    he' e (Or.inl ⟨i,ha.subset hi',rfl⟩) ht'.1 hx
  obtain ⟨u,hu⟩ := hf ⟨e,hm'⟩
  have hplay : G.play p z = u := Slots.first_eq_of_inj
    (hi.mono (show eligible p z.1 (G.events z.2) ⊆ _ from fun _ hx => hx.1)) hu
  change t ≤ elapsed (G.play p z) at hz
  rw [hplay] at hz
  exact ht'.2.not_ge ((hz.trans (min_le_right _ _)).trans (hu.2 e hm'))

private theorem elapsed_bound (h : G.bounded B) (ha : (S : Set ℕ) = G.active)
    {p : Policy} (hp : G.Legal p) (hr : r ∈ Icc (0:ℝ) 1)
    (he : ∀ᵐ z ∂uniform.prod G.sample, ∀ e ∈ G.events z.2, 1-r < e.1 → 0 < amount e →
      e ∈ eligible p z.1 (G.events z.2)) :
    (∫ z, elapsed (G.play p z) ∂uniform.prod G.sample) ≤ 1 - (1-Q G S)*r^2/2 := by
  have := sample_prob h
  let f (u : ℝ) := (uniform.prod G.sample).real {z | u ≤ elapsed (G.play p z)}
  have hm : Antitone f :=
    fun _ _ huv => measureReal_mono (fun _ hz => huv.trans hz)
  have hi := Clip.elapsed_int h hp
  have hτ := Clip.elapsed_range h p
  rw [hi.integral_eq_integral_Ioc_meas_le (hτ.mono fun _ hz => hz.1) (hτ.mono fun _ hz => hz.2)]
  change (∫ u in Ioc (0:ℝ) 1, f u) ≤ _
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1-r)
      hm.intervalIntegrable hm.intervalIntegrable]
  have hs := sub_nonneg.mpr hr.2
  have ht := sub_le_self 1 hr.1
  have h₁ : (∫ u in (0:ℝ)..1-r, f u) ≤ ∫ _ in (0:ℝ)..1-r, (1:ℝ) :=
    intervalIntegral.integral_mono_on hs hm.intervalIntegrable intervalIntegrable_const
      (fun _ _ => (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have hc : Continuous (fun u => (1-Q G S)*(u-(1-r))) := by fun_prop
  have h₂ : (∫ u in (1-r)..1, f u) ≤ ∫ u in (1-r)..1, 1 - (1-Q G S)*(u-(1-r)) :=
    intervalIntegral.integral_mono_on ht hm.intervalIntegrable
      ((continuous_const.sub hc).intervalIntegrable _ _)
      (fun _ hu => survival_bound h ha hp hs hu he)
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [intervalIntegral.integral_const,intervalIntegral.integral_sub
    intervalIntegrable_const (hc.intervalIntegrable _ _),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f := fun u => u)
    (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,integral_id,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

private theorem price_le (h : Setup G) (hS : (S : Set ℕ) ⊆ G.active) (ht : t ∈ Ioo (0:ℝ) 1)
    (E : Set Event) (e : Event) (he : e.1 ∈ Ioc (0:ℝ) 1) :
    (G.subset S t).price E e ≤ G.v S (t*(1-e.1)) := by
  let F := G.subset S t
  let U := {i ∈ F.active | i+1 ≠ source e ∧ ∀ b ∈ E, source b ≠ i+1}
  have hu : U ⊆ (S : Set ℕ) := fun _ hi => hi.1.2
  have hst : t*(1-e.1) ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ht.1.le (sub_nonneg.mpr he.2),
      (mul_le_of_le_one_right ht.1.le (sub_le_self 1 he.1.le)).trans ht.2.le⟩
  have hr : remaining e = 1-e.1 := by
    rw [remaining,min_eq_right (sub_le_self 1 he.1.le),max_eq_right (sub_nonneg.mpr he.2)]
  have hsub : F.subset U (remaining e) = G.subset U (t*(1-e.1)) := by
    have ha : F.active ∩ U = G.active ∩ U :=
      (inter_eq_right.mpr (show U ⊆ F.active from fun _ hi => hi.1)).trans
        (inter_eq_right.mpr (hu.trans hS)).symm
    rw [Game.subset,Game.subset,ha,hr]
    simp only [F,Game.subset,h.zero,smul_zero]
    rw [← mul_assoc,mul_comm (1-e.1)]
  change (F.subset U (remaining e)).V ≤ _
  rw [hsub]
  exact v_mono h.unit.1.1.choose_spec hst hu

private theorem fraction {E : Normal} (h : Setup G) (hS : (S : Set ℕ) ⊆ G.active)
    (htd : T₀ E.rate ≤ Movement.duration G S) (ht : t ∈ Ioo (0:ℝ) 1) (hx : G.v S t = x)
    (hs : s ∈ Icc (0:ℝ) t) :
    ∃ u ∈ Icc (0:ℝ) 1, (data E).φ x s = u^2 ∧
      ∀ v ∈ Ioc (0:ℝ) 1, 1-u < v → G.v S (t*(1-v)) < E.a := by
  have ht0 := T₀_pos E.rate
  have hstep (v : ℝ) (hv : v ∈ Ioc (0:ℝ) 1) :
      T₀ E.rate * (s*v) ≤ x - G.v S (t*(1-v)) := by
    have hu : t*(1-v) ≤ t := mul_le_of_le_one_right ht.1.le (sub_le_self 1 hv.1.le)
    have h₁ := slope_closed h.unit h.zero hS
      (show t*(1-v) ∈ Icc (0:ℝ) 1 from ⟨mul_nonneg ht.1.le (sub_nonneg.mpr hv.2),
        hu.trans ht.2.le⟩) ⟨hu,ht.2.le⟩
    rw [hx,show t-t*(1-v) = t*v by ring] at h₁
    exact (mul_le_mul htd (mul_le_mul_of_nonneg_right hs.2 hv.1.le)
      (mul_nonneg hs.1 hv.1.le) (ht0.le.trans htd)).trans h₁
  change ∃ u ∈ Icc (0:ℝ) 1, (if s = 0 then ind (x ≤ E.a) else
    pos (1 - pos (x-E.a)/(T₀ E.rate*s))^2) = u^2 ∧ _
  by_cases ha : x ≤ E.a
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,?_,fun v hv _ => ?_⟩
    · simp [ind,ha,pos]
    have hu : t*(1-v) < t := mul_lt_of_lt_one_right ht.1 (sub_lt_self _ hv.1)
    exact (v_strict h hS ⟨mul_nonneg ht.1.le (sub_nonneg.mpr hv.2),hu.le.trans ht.2.le⟩
      (Ioo_subset_Icc_self ht) hu).trans_le (hx.le.trans ha)
  by_cases hz : s = 0
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,by simp [hz,ind,ha],fun _ hv hl => ?_⟩
    rw [sub_zero] at hl
    exact (hv.2.not_gt hl).elim
  have hpos := mul_pos ht0 (lt_of_le_of_ne hs.1 (Ne.symm hz))
  rw [ite_eq_right hz,show pos (x-E.a) = x-E.a from max_eq_left (sub_nonneg.mpr (not_le.mp ha).le)]
  let d := (x-E.a)/(T₀ E.rate*s)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr (not_le.mp ha).le) hpos.le
  refine ⟨pos (1-d),⟨le_max_right _ _,max_le (sub_le_self _ hd) zero_le_one⟩,rfl,
    fun v hv hl => ?_⟩
  have hvd : d < v := by
    unfold pos at hl
    rcases max_choice (1-d) 0 with he|he <;> rw [he] at hl <;> linarith [hv.2]
  have hw := (div_lt_iff₀' hpos).mp hvd
  rw [mul_assoc] at hw
  linarith only [hw,hstep v hv]

theorem upper_slope {E : Normal} (h : Setup G) (_ha : 0 < E.a)
    (hl : ∀ i ∈ G.active, ∀ᵐ y ∂G.law i, y = 0 ∨ E.a ≤ y)
    (hS : (S : Set ℕ) ⊆ G.active)
    (htd : T₀ E.rate ≤ Movement.duration G S) (ht : t ∈ Ioo (0:ℝ) 1)
    (hx : G.v S t = x) (hs : s ∈ Icc (0:ℝ) t) (hr : r ∈ Ioo (0:ℝ) t) :
    x - G.v S r ≤ (1-(1-Q G S)*(data E).φ x s/2)*(t-r) := by
  obtain ⟨B,hB⟩ := h.unit.1.1
  let F := G.subset S t
  have hf : F.bounded B := bounded_subset hB S (Ioo_subset_Icc_self ht)
  have hj : 0 < F.J := by change 0 < t*G.J; rw [h.unit.2.1,mul_one]; exact ht.1
  have hp := Cut.legal_opt hf h.unit.1.2.1 hj
  have := sample_prob hf
  have hν : F.ν = 0 := by simp [F,Game.subset,h.zero]
  have h₀ : (S : Set ℕ) = F.active := (inter_eq_right.mpr hS).symm
  obtain ⟨u,hu,he,hu'⟩ := fraction h hS htd ht hx hs
  have ha : ∀ᵐ w ∂F.sample, ∀ e ∈ F.events w, amount e = 0 ∨ E.a ≤ amount e := by
    exact amounts_ae (p := fun y => y = 0 ∨ E.a ≤ y) hf (Or.inl rfl)
      (fun i hi => hl i hi.1) (by simp [hν])
  have hd : (∫ z, elapsed (F.play F.optimal z) ∂uniform.prod F.sample) ≤
      1-(1-Q G S)*(data E).φ x s/2 := by
    rw [he]
    change _ ≤ 1 - (1-Q F S)*u^2/2
    refine elapsed_bound hf h₀ hp hu ?_
    have mq := (measurePreserving_snd (μ := uniform) (ν := F.sample)).quasiMeasurePreserving
    filter_upwards [mq.ae ha,mq.ae (times_ae hf)] with z hz ht' e hm hu hp'
    refine ⟨hm,?_⟩
    exact (price_le h hS ht _ e (ht' _ hm)).trans_lt
      ((hu' e.1 (ht' _ hm) hu).trans_le ((hz e hm).resolve_left hp'.ne'))
  have hh := Thin.compare (bounded_subset hB S (show r ∈ Icc (0:ℝ) 1 from
    ⟨hr.1.le,(hr.2.trans ht.2).le⟩)) hf rfl rfl (right_mem_Icc.mpr zero_le_one)
    (by simp [F,Game.subset,h.zero]) rfl hp
  have hval : F.value F.optimal = x := (Next.optimal hf h.unit.1.2.1 hj).trans hx
  rw [hval,show (G.subset S r).J - F.J = r-t by simp [F,Game.subset,h.unit.2.1]] at hh
  change x - (G.subset S r).V ≤ _
  linarith only [hh,mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hr.2.le)]

end Sharp.Prices.Crossings
