module

public import ProphetSecretary.Proofs.Games.NextSplit
public import ProphetSecretary.Proofs.Games.NextLabels
public import ProphetSecretary.Proofs.Games.NextBatch

/-! Conditional on no earlier arrival, clocks remain independent uniforms
on the remaining interval, and the stream rate per unit time is unchanged. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Next
open Game
variable {G : Game} {B : ℝ} {e : Event} {f g : Test}

def push (p : ℝ × ℝ) (b : Batch) : Batch := (b.1+1,Slots.prepend (p,b.2))

theorem push_meas (p : ℝ × ℝ) : Measurable (push p) := by
  refine Measurable.prodMk (by fun_prop) (Measurable.of_eval fun i => ?_)
  cases i
  · exact measurable_const
  · rename_i i
    exact (measurable_pi_apply i).comp measurable_snd

theorem push_cloud (p : ℝ × ℝ) (b : Batch) : cloud (push p b) = insert p (cloud b) := by
  ext a
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases i
    · exact Or.inl rfl
    · exact Or.inr ⟨_,Nat.lt_of_succ_lt_succ hi,rfl⟩
  · rintro (rfl|⟨i,hi,rfl⟩)
    · exact ⟨0,Nat.zero_lt_succ _,rfl⟩
    · exact ⟨i+1,Nat.succ_lt_succ hi,rfl⟩

theorem obs_insert (hf : Obs G f) (he : source e ∈ G.indices) :
    Obs (G.without (source e)) (fun E => f (insert e E)) := by
  rcases e with ⟨t,j,x⟩
  change j ∈ G.indices at he
  cases j with
  | zero =>
    have heq (w : Draw) : insert (t,0,x) (offers (G.without 0) w) =
        offers G (w.1,push (t,x) w.2) := by
      simp [offers,pointsOf,push_cloud,without,union_insert]
    unfold Obs
    simp only [source,heq]
    exact (show Measurable _ from hf).comp
      (measurable_fst.prodMk ((push_meas (t,x)).comp measurable_snd))
  | succ i =>
    have hi : i ∈ G.active := by simpa [indices] using he
    let ins := fun w : Draw => (Function.update w.1 i (t,x),w.2)
    have hm : Measurable ins := by
      refine Measurable.prodMk (Measurable.of_eval fun k => ?_) measurable_snd
      by_cases hk : k = i
      · subst k
        simp only [Function.update_self]
        exact measurable_const
      · simp only [Function.update_of_ne hk]
        fun_prop
    have heq (w : Draw) : insert (t,i+1,x) (offers (G.without (i+1)) w) =
        offers G (ins w) := by
      ext a
      constructor
      · rintro (rfl|⟨k,hk,rfl⟩|hs)
        · exact Or.inl ⟨i,hi,by simp [ins]⟩
        · have hn : k ≠ i := fun h => hk.2 (by rw [h])
          exact Or.inl ⟨k,hk.1,by simp [ins,hn]⟩
        · exact Or.inr hs
      · rintro (⟨k,hk,rfl⟩|hs)
        · by_cases hn : k = i
          · exact Or.inl (by simp [ins,hn])
          · exact Or.inr (Or.inl ⟨k,⟨hk,by simpa⟩,by simp [ins,hn]⟩)
        · exact Or.inr (Or.inr hs)
    unfold Obs
    simp only [source,heq]
    exact (show Measurable _ from hf).comp hm

def moved (G : Game) (t : ℝ) (w : Draw) : Draw :=
  (shifted G t w.1, w.2.1, fun i => later t (w.2.2 i))

theorem moved_meas (G : Game) (t : ℝ) : Measurable (moved G t) := by
  refine ((shifted_meas G t).comp measurable_fst).prodMk (measurable_snd.fst.prodMk
    (Measurable.of_eval fun i => (later_meas t).comp ?_))
  exact Measurable.eval measurable_snd.snd

theorem move_offers (G : Game) (t : ℝ) (w : Draw) :
    offers G (moved G t w) = advance t '' offers G w := by
  ext e
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨_,⟨i,hi,rfl⟩,rfl⟩)
    · exact ⟨_,Or.inl ⟨i,hi,rfl⟩,by simp [moved,shifted,hi,later,advance,source,amount]⟩
    · exact ⟨_,Or.inr ⟨_,⟨i,hi,rfl⟩,rfl⟩,rfl⟩
  · rintro ⟨_,(⟨i,hi,rfl⟩|⟨_,⟨i,hi,rfl⟩,rfl⟩),rfl⟩
    · exact Or.inl ⟨i,hi,by simp [moved,shifted,hi,later,advance,source,amount]⟩
    · exact Or.inr ⟨_,⟨i,hi,rfl⟩,rfl⟩


def future (G : Game) (t : ℝ) : Game := {G with ν := ENNReal.ofReal (1-t) • G.ν}

theorem after_formula (h : G.bounded B) (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    (ht : e.1 ∈ Ico 0 1) :
    ∃ a : ℝ≥0∞, ∀ f : Test, Obs G (fun E => f (insert e E)) →
      onAfter G f e = a * (∫⁻ w, f (insert e (advance e.1 '' offers G w)) ∂law (future G e.1)) := by
  have := clocks_prob h
  have : IsFiniteMeasure G.ν := ⟨hν⟩
  let ν := ENNReal.ofReal (1-e.1) • G.ν
  have hν' : IsFiniteMeasure ν :=
    ⟨by rw [show ν = _ from rfl,smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν⟩
  obtain ⟨a,hs⟩ := batch_after G.ν ht
  refine ⟨ENNReal.ofReal (1-e.1)^G.active.ncard * a,fun f hf => ?_⟩
  let F := fun w : Draw => f (insert e (offers G w))
  have hm : Measurable F := hf
  let Q := fun w : Draw => f (insert e (advance e.1 '' offers G w))
  have hq : Measurable Q := by
    have hu := hm.comp (moved_meas G e.1)
    simpa only [Function.comp_def,F,move_offers] using hu
  change (∫⁻ w in afterLabels G e.1 ×ˢ afterBatch e.1, F w
    ∂(Measure.infinitePi G.clocks).prod (batchLaw G.ν)) =
    _ * (∫⁻ w, Q w ∂(Measure.infinitePi G.clocks).prod (batchLaw ν))
  rw [← Measure.prod_restrict,lintegral_prod F hm.aemeasurable,labels_map h ha ht,
    lintegral_smul_measure,smul_eq_mul,lintegral_map hm.lintegral_prod_right' (shifted_meas G _),
    lintegral_prod Q hq.aemeasurable,mul_assoc,← lintegral_const_mul _ hq.lintegral_prod_right']
  congr 1
  apply lintegral_congr
  intro l
  let R := fun A : Set (ℝ × ℝ) => f (insert e
    ((fun i => ((shifted G e.1 l i).1,i+1,(shifted G e.1 l i).2)) '' G.active ∪
      (fun p : ℝ × ℝ => (p.1,0,p.2)) '' A))
  have hr : Measurable (fun b => R (cloud b)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  refine (hs R hr).trans ?_
  congr 1
  apply lintegral_congr
  intro b
  have he : later e.1 '' cloud b = cloud (moved G e.1 (l,b)).2 := by
    rw [cloud,image_image]
    rfl
  change R (later e.1 '' cloud b) = _
  rw [he]
  exact congrArg (fun E => f (insert e E)) (move_offers G e.1 (l,b))


theorem bounded_without (h : G.bounded B) (j : ℕ) : (G.without j).bounded B :=
  bounded_active_subset h (fun _ hi => hi.1)

theorem bounded_rest (h : G.bounded B) (ht : e.1 ∈ Ioo (0:ℝ) 1) :
    (rest G e).bounded B :=
  bounded_subset (bounded_without h _) univ ⟨sub_nonneg.mpr ht.2.le,sub_le_self 1 ht.1.le⟩

theorem finite_rest (ha : G.active.Finite) (e : Event) : (rest G e).active.Finite :=
  ha.subset (fun _ hi => hi.1.1)

theorem rate_rest (hν : G.ν univ < ⊤) (e : Event) : (rest G e).ν univ < ⊤ := by
  simp only [rest,Game.subset,without,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν

def NextLe (G : Game) (f g : Test) :=
  ∀ e : Event, source e ∈ G.indices → e.1 ∈ Ioo (0:ℝ) 1 → 0 ≤ amount e →
    (∫⁻ w, f (insert e (advance e.1 '' offers (rest G e) w)) ∂law (rest G e)) ≤
    ∫⁻ w, g (insert e (advance e.1 '' offers (rest G e) w)) ∂law (rest G e)

theorem after_le (h : G.bounded B) (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    (hf : Obs G f) (hg : Obs G g) (hu : NextLe G f g)
    (he : source e ∈ G.indices) (ht : e.1 ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ amount e) :
    onAfter (G.without (source e)) f e ≤ onAfter (G.without (source e)) g e := by
  have hw := bounded_without h (source e)
  obtain ⟨a,hs⟩ := after_formula hw (ha.subset (fun _ hi => hi.1)) hν
    (e:=e) ⟨ht.1.le,ht.2⟩
  rw [hs f (obs_insert hf he),hs g (obs_insert hg he)]
  have heq (w : Draw) : offers (G.without (source e)) w = offers (rest G e) w := by
    simp [offers,rest,Game.subset]
  have hl : law (future (G.without (source e)) e.1) = law (rest G e) := by
    simp [law,rest,Game.subset,future]
  simp_rw [heq,hl]
  exact mul_le_mul_right (hu e he ht hx) _

theorem earliest_le (h : G.bounded B) (ha : G.active.Finite) (hν : G.ν univ < ⊤)
    (hf : Obs G f) (hg : Obs G g) (hu : NextLe G f g)
    {j : ℕ} (hj : j ∈ G.indices) : earliestPart G f j ≤ earliestPart G g j := by
  have hx : ∀ᵐ x ∂G.marks j, 0 ≤ x := by
    cases j with
    | zero => exact h.2.2.2.1.mono fun _ hy => hy.1
    | succ i => exact (h.2.2.1 i (by simpa [indices] using hj)).1.2.1
  have : IsFiniteMeasure (G.marks j) := by
    cases j with
    | zero => exact ⟨hν⟩
    | succ i =>
      have := (h.2.2.1 i (by simpa [indices] using hj)).1.1
      change IsFiniteMeasure (G.law i)
      infer_instance
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
    rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,Measure.quasiMeasurePreserving_snd.ae hx] with a ha' hx'
  exact after_le h ha hν hf hg hu (e:=point j a) hj ha' hx'

end Sharp.PS.Next
