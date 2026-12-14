module

public import ProphetSecretary.Proofs.Fixed.Information
public import ProphetSecretary.Proofs.Games.NextStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Follow the fixed plan up to the sure offer, then use optimal continuation. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.Fixed.Rank
open Loss Reduction Game Gain Gain.Info
variable {F : Reduction} {A S : Finset ℕ} {t : ℝ} {w : Sample}


def switch (F : Reduction) : Policy := fun u E e =>
  if source e = 1 ∨ (∃ b ∈ E, source b = 1) then F.E.G.optimal u E e else F.test u E e

theorem switch_legal (h : F.base) (hr : Regular F) : F.E.G.Legal (switch F) := by
  obtain ⟨B,hB⟩ := h.1.1.1
  apply legal_finite hB h.2.2.1 h.2.1
  intro e he
  have ho := PS.Cut.legal_opt hB (bonus_zero h) (by rw [rate_one h]; norm_num)
  let D := {z : ℝ × Sample | source (e z.2) = 1 ∨ (z.2.1 0).1 < (e z.2).1}
  have hd : MeasurableSet D := by
    have h₀ := measurableSet_eq_fun he.snd.fst (measurable_const (a := (1:ℕ)))
    have ht := measurableSet_lt ((measurable_pi_apply 0).comp
      (measurable_fst (α := ℕ → Info.Pair) (β := ℕ → Batch))).fst he.fst
    exact measurable_snd (h₀.union ht)
  convert (hd.inter (ho.2.1 e he)).union (hd.compl.inter ((test_legal h hr).2.1 e he)) using 1
  ext z
  change e z.2 ∈ eligible _ _ _ ↔ _
  simp only [eligible,mem_ofPred_eq,switch,seen h,D,mem_union,mem_inter_iff,mem_compl_iff]
  split <;> tauto

def postValue (F : Reduction) (A : Finset ℕ) (q : A → Info.Pair) :=
  F.E.G.score (first (eligible (F.E.G.subset A 1).optimal 0 (offers A q)))

theorem opt_legal (h : F.base) (A : Finset ℕ) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    (F.E.G.subset A s).Legal (F.E.G.subset A s).optimal := by
  obtain ⟨B,hB⟩ := h.1.1.1
  exact PS.Cut.legal_opt (bounded_subset hB A (Ioc_subset_Icc_self hs)) (bonus_zero h)
    (by simpa only [Game.subset,rate_one h,mul_one] using hs.1)

theorem postValue_meas (h : F.base) (hA : ↑A ⊆ F.labels) :
    Measurable (postValue F A) := by
  have hm : Measurable (embed A) := by
    refine Measurable.prodMk (Measurable.of_eval fun i => ?_) measurable_const
    by_cases hi : i ∈ A
    · simp only [dite_eq_left hi]
      exact measurable_pi_apply _
    · simp only [dite_eq_right hi]
      exact measurable_const
  have he : postValue F A = paid (F.E.G.subset A 1) (F.E.G.subset A 1).optimal ∘ embed A := by
    funext q
    have hz : stream (embed A q) = ∅ := by simp [stream,cloud,embed]
    have hv : view A (embed A q) = q := by funext j; simp [view,embed,j.property]
    have ho := offers_view A (embed A q)
    rw [hv] at ho
    simp only [Function.comp_apply,paid,play,events _ hz,active hA,postValue,ho]
    simp only [Game.score,Game.subset,one_mul]
  rw [he]
  exact (paid_meas (opt_legal h A (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩))).comp hm

open PS.Next in
theorem advance_price (G : Game) {e : Event} (H : Set Event)
    (he : e.1 ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ico 0 1) :
    (G.subset A 1).price {b ∈ advance t '' H | b.1 < (advance t e).1} (advance t e) =
      (G.subset A (1-t)).price {b ∈ H | b.1 < e.1} e := by
  have hp := sub_pos.mpr ht.2
  have hu : (advance t e).1 ∈ Icc (0:ℝ) 1 := by
    refine ⟨add_nonneg ht.1 (mul_nonneg hp.le he.1.le),?_⟩
    change t+(1-t)*e.1 ≤ 1
    linarith only [mul_le_of_le_one_right hp.le he.2]
  have hx : remaining (advance t e) = remaining e * (1-t) := by
    simp only [remaining,rem_eq hu,rem_eq (Ioc_subset_Icc_self he)]
    unfold advance
    ring
  have hf : {b ∈ advance t '' H | b.1 < (advance t e).1} =
      advance t '' {b ∈ H | b.1 < e.1} := by
    ext a
    simp only [mem_ofPred_eq,mem_image]
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,hl⟩
      exact ⟨b,⟨hb,(mul_lt_mul_iff_right₀ hp).mp (lt_of_add_lt_add_left hl)⟩,rfl⟩
    · rintro ⟨b,⟨hb,hl⟩,rfl⟩
      exact ⟨⟨b,hb,rfl⟩,add_lt_add_right (mul_lt_mul_of_pos_left hl hp) _⟩
  rw [hf,price,price,hx,v,v]
  apply congrArg Game.V
  simp only [Game.subset,ENNReal.ofReal_mul (show 0 ≤ remaining e from le_max_left _ _),
    mul_smul,mul_assoc,one_mul,ENNReal.ofReal_one,one_smul,forall_mem_image,advance,source]


theorem postValue_ae (h : F.base) (hA : ↑A ⊆ F.labels) (ht : t ∈ Ico 0 1) :
    ∀ᵐ w ∂(F.E.G.subset A (1-t)).sample,
    postValue F A (future A t w) = t + paid (F.E.G.subset A (1-t)) (F.E.G.subset A (1-t)).optimal w := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have hH := bounded_subset hB A (Ioc_subset_Icc_self (s_mem ht))
  filter_upwards [PS.Clocks.empty_stream hH (by simp [Game.subset,h.2.1]),
    times_distinct hH,times_ae hH] with w he hi hm
  let R := F.E.G.subset A (1-t)
  have heq : offers A (future A t w) = PS.Next.advance t '' R.events w := by
    unfold R
    rw [events _ he,active hA]
    ext e
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨point w j,⟨j.val,j.property,rfl⟩,rfl⟩
    · rintro ⟨_,⟨j,hj,rfl⟩,rfl⟩
      exact ⟨⟨j,hj⟩,rfl⟩
  have hf : eligible (F.E.G.subset A 1).optimal 0 (offers A (future A t w)) =
      PS.Next.advance t '' eligible R.optimal 0 (R.events w) := by
    rw [heq]
    ext e
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,hp⟩
      unfold Game.optimal at hp
      rw [advance_price _ _ (hm b hb) ht] at hp
      exact ⟨b,⟨hb,hp⟩,rfl⟩
    · rintro ⟨b,⟨hb,hp⟩,rfl⟩
      refine ⟨⟨b,hb,rfl⟩,?_⟩
      unfold Game.optimal
      rw [advance_price _ _ (hm b hb) ht]
      exact hp
  rw [postValue,hf]
  refine score_later h A ?_ (hi.mono fun _ hx => hx.1) (fun e he => (hm e he.1).2) ht
  apply Set.Finite.subset _ (show eligible _ _ _ ⊆ R.events w from fun _ hx => hx.1)
  unfold R
  rw [events _ he,active hA]
  exact A.finite_toSet.image _

def err (F : Reduction) (A : Finset ℕ) (t : ℝ) (q : A → Info.Pair) :=
  t + max F.d (F.E.G.v A (1-t)) -
    (if F.E.G.v A (1-t) < F.d then t+F.d else postValue F A q)

theorem err_meas (h : F.base) (hA : ↑A ⊆ F.labels) (t : ℝ) :
    Measurable (err F A t) := by
  unfold err
  by_cases hh : F.E.G.v A (1-t) < F.d
  · simp only [ite_eq_left hh]
    exact measurable_const
  simp only [ite_eq_right hh]
  exact measurable_const.sub (postValue_meas h hA)

theorem err_zero (h : F.base) (hA : ↑A ⊆ F.labels) (ht : t ∈ Ico 0 1) :
    (∫ w, err F A t (future A t w) ∂(F.E.G.subset A (1-t)).sample) = 0 := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have hH := bounded_subset hB A (Ioc_subset_Icc_self (s_mem ht))
  have := sample_prob hH
  unfold err
  by_cases hh : F.E.G.v A (1-t) < F.d
  · simp [hh,max_eq_left hh.le]
  simp only [ite_eq_right hh,max_eq_right (not_lt.mp hh)]
  have hl := opt_legal h A (s_mem ht)
  let R := F.E.G.subset A (1-t)
  calc
    _ = ∫ w, F.E.G.v A (1-t) - paid R R.optimal w ∂R.sample := by
      apply integral_congr_ae
      filter_upwards [postValue_ae h hA ht] with w hw
      rw [hw,add_sub_add_left_eq_sub]
    _ = _ := by
      rw [integral_sub (integrable_const _) (paid_int hH hl (fun _ _ _ => rfl)),
        paid_value hH hl (fun _ _ _ => rfl),PS.Next.optimal hH (bonus_zero h)
          (by simpa only [Game.subset,rate_one h,mul_one] using (s_mem ht).1)]
      simp [v]

end Sharp.Fixed.Rank
