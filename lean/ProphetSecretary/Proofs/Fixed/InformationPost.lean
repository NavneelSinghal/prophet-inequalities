module

public import ProphetSecretary.Proofs.Fixed.InformationRules
public import ProphetSecretary.Proofs.Fixed.Regular
public import ProphetSecretary.Proofs.Games.NextLabels
public import ProphetSecretary.Proofs.Games.LocalFiniteness
public import ProphetSecretary.Proofs.Games.SlotsTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.Fixed.Gain
open Loss Reduction Game

variable {F : Reduction} {A S : Finset ℕ} {s t B : ℝ} {i : ℕ}

namespace Info
open PS.Next

def offers (A : Finset ℕ) (q : A → Pair) : Set Event :=
  range fun j : A => ((q j).1,j.val+1,(q j).2)

def possible (F : Reduction) (E : Set Event) :=
  {e ∈ E | F.d+F.G*F.plan.v (remaining e) < amount e}

def raw (F : Reduction) (A : Finset ℕ) (q : A → Pair) :=
  F.E.G.score (first (possible F (offers A q)))

def embed (A : Finset ℕ) (q : A → Pair) : Sample :=
  (fun i => if hi : i ∈ A then q ⟨i,hi⟩ else (0,0), fun _ => (0,fun _ => (0,0)))

theorem active (hA : ↑A ⊆ F.labels) (s : ℝ) :
    (F.E.G.subset A s).active = A :=
  inter_eq_self_of_subset_right (fun _ hi => (hA hi).1)

theorem offers_view (A : Finset ℕ) (w : Sample) :
    offers A (view A w) = point w '' (A : Set ℕ) := by
  ext e
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j.val,j.property,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j,hj⟩,rfl⟩

theorem raw_meas (h : F.base) (hr : Regular F) (hA : ↑A ⊆ F.labels) :
    Measurable (raw F A) := by
  have hm : Measurable (embed A) := by
    refine Measurable.prodMk (Measurable.of_eval fun i => ?_) measurable_const
    by_cases hi : i ∈ A
    · simp only [dite_eq_left hi]
      exact measurable_pi_apply _
    · simp only [dite_eq_right hi]
      exact measurable_const
  have he : raw F A = paid (F.E.G.subset A (1-0)) (post F 0) ∘ embed A := by
    funext q
    have hz : stream (embed A q) = ∅ := by simp [stream,cloud,embed]
    have hv : view A (embed A q) = q := by funext j; simp [view,embed,j.property]
    have ho := offers_view A (embed A q)
    rw [hv] at ho
    have hp : eligible (post F 0) 0 (point (embed A q) '' (A : Set ℕ)) =
        possible F (offers A q) := by
      rw [ho]
      simp only [eligible,possible,post,advance,remaining,sub_zero,one_mul,zero_add]
    simp only [Function.comp_apply,paid,play,events _ hz,active hA,hp,raw]
    simp only [
      Game.score,Game.subset,sub_zero,one_mul]
  rw [he]
  exact (paid_meas (post_legal h hr A (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩))).comp hm


theorem possible_future (hA : ↑A ⊆ F.labels) {w : Sample} (he : stream w = ∅) (t : ℝ) :
    possible F (offers A (future A t w)) =
      advance t '' eligible (post F t) 0 ((F.E.G.subset A (1-t)).events w) := by
  rw [events _ he,active hA]
  ext e
  constructor
  · rintro ⟨⟨j,rfl⟩,hp⟩
    exact ⟨point w j,⟨⟨j.val,j.property,rfl⟩,hp⟩,rfl⟩
  · rintro ⟨_,⟨⟨j,hj,rfl⟩,hp⟩,rfl⟩
    exact ⟨⟨⟨j,hj⟩,rfl⟩,hp⟩

theorem score_later (h : F.base) (A : Finset ℕ) {E : Set Event} (hf : E.Finite)
    (hi : E.InjOn Prod.fst) (hm : ∀ e ∈ E, e.1 ≤ 1) (ht : t ∈ Ico 0 1) :
    F.E.G.score (first (advance t '' E)) =
      t + (F.E.G.subset A (1-t)).score (first E) := by
  rcases E.eq_empty_or_nonempty with rfl|hn
  · simp [first,firstIn,expiry,Game.score,Game.subset,elapsed,amount,rate_one h,bonus_zero h]
  have hs := sub_pos.mpr ht.2
  obtain ⟨e,he,hmin⟩ := exists_min_image _ Prod.fst hf hn
  have ha : (advance t '' E).InjOn Prod.fst := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ heq
    exact congrArg (advance t) (hi ha hb (mul_left_cancel₀ hs.ne' (add_left_cancel heq)))
  have hb : firstIn (advance t '' E) (advance t e) := by
    refine ⟨mem_image_of_mem _ he, ?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hmin b hb) hs.le) _
  rw [PS.Slots.first_eq_of_inj ha hb, PS.Slots.first_eq_of_inj hi ⟨he,hmin⟩]
  have hu : t + (1-t)*e.1 ≤ 1 := by nlinarith [hm e he]
  simp only [Game.score,Game.subset,elapsed,advance,amount,rate_one h,bonus_zero h,
    min_eq_right hu,min_eq_right (hm e he)]
  ring

theorem s_mem (ht : t ∈ Ico 0 1) : 1-t ∈ Ioc (0:ℝ) 1 :=
  ⟨sub_pos.mpr ht.2,sub_le_self _ ht.1⟩

theorem raw_ae (h : F.base) (hA : ↑A ⊆ F.labels) (ht : t ∈ Ico 0 1) :
    ∀ᵐ w ∂(F.E.G.subset A (1-t)).sample,
    raw F A (future A t w) = t + paid (F.E.G.subset A (1-t)) (post F t) w := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have hH := bounded_subset hB A (Ioc_subset_Icc_self (s_mem ht))
  filter_upwards [PS.Clocks.empty_stream hH (by simp [Game.subset,h.2.1]),
    times_distinct hH,times_ae hH] with w he hi hm
  rw [raw,possible_future hA he]
  refine score_later h A ?_ (hi.mono fun _ hx => hx.1) (fun e he => (hm e he.1).2) ht
  apply Set.Finite.subset _ (show eligible _ _ _ ⊆ (F.E.G.subset A (1-t)).events w from
    fun _ hx => hx.1)
  rw [events _ he,active hA]
  exact A.finite_toSet.image _


def delta (F : Reduction) (A : Finset ℕ) (t : ℝ) (q : A → Pair) :=
  t + max F.d (F.E.G.v A (1-t)) - (if 1-t ≤ F.a then t+F.d else raw F A q)

theorem delta_meas (h : F.base) (hr : Regular F) (hA : ↑A ⊆ F.labels) (t : ℝ) :
    Measurable (delta F A t) := by
  unfold delta
  by_cases hh : 1-t ≤ F.a
  · simp only [ite_eq_left hh]
    exact measurable_const
  simp only [ite_eq_right hh]
  exact measurable_const.sub (raw_meas h hr hA)

def advantage (F : Reduction) (A : Finset ℕ) (t : ℝ) :=
  max F.d (F.E.G.v A (1-t)) -
    (if 1-t ≤ F.a then F.d else (F.E.G.subset A (1-t)).value (post F t))

theorem delta_eq (h : F.base) (hr : Regular F) (hA : ↑A ⊆ F.labels) (ht : t ∈ Ico 0 1) :
    (∫ w, delta F A t (future A t w) ∂(F.E.G.subset A (1-t)).sample) = advantage F A t := by
  obtain ⟨B,hB⟩ := h.1.1.1
  have hH := bounded_subset hB A (Ioc_subset_Icc_self (s_mem ht))
  have := sample_prob hH
  unfold delta advantage
  by_cases hh : 1-t ≤ F.a
  · simp [hh]
  simp only [ite_eq_right hh]
  have hl := post_legal h hr A ht
  rw [← paid_value hH hl (fun _ _ _ => rfl)]
  calc
    _ = ∫ w, max F.d (F.E.G.v A (1-t)) - paid (F.E.G.subset A (1-t)) (post F t) w
        ∂(F.E.G.subset A (1-t)).sample := by
      apply integral_congr_ae
      filter_upwards [raw_ae h hA ht] with w hw
      rw [hw,add_sub_add_left_eq_sub]
    _ = _ := by
      rw [integral_sub (integrable_const _) (paid_int hH hl (fun _ _ _ => rfl))]
      simp
end Info
end Sharp.Fixed.Gain
