module

public import ProphetSecretary.Proofs.Games.ClipPay
public import ProphetSecretary.Proofs.Games.ClipReach

/-! Finish at:clip. For positive running reward we use the threshold
rule from lem:slope, whose optimality does not need the clipping lemma.
For zero running reward the payment bound works for every policy. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Clip
open Game
variable {n : ℕ} {X : Family n}

theorem reward_parts {G : Game} {B : ℝ} (h : G.bounded B) (hb : G.bonus = 0)
    {r : Policy} (hr : G.Legal r) :
    G.value r = (∫ z, amount (G.play r z) ∂uniform.prod G.sample) +
      G.J * ∫ z, elapsed (G.play r z) ∂uniform.prod G.sample := by
  simp only [value,score,hb,zero_mul,add_zero]
  rw [integral_add (integrable_amount h hr) ((elapsed_int h hr).const_mul _),
    integral_const_mul]

theorem online_le (hX : ∀ i, Offer (X i))
    (hopt : 0 < (clipped X).J → (clipped X).Legal (clipped X).optimal ∧
      (clipped X).value (clipped X).optimal = (clipped X).V) :
    (clipped X).V ≤ secretary X := by
  let G := clipped X
  have h := bounded hX
  rcases h.2.1.eq_or_lt with hj|hj
  · refine csSup_le ⟨_,wait,G.wait_legal,rfl⟩ ?_
    rintro _ ⟨r,hr,rfl⟩
    rw [reward_parts h rfl hr,← hj,zero_mul,add_zero]
    apply le_trans _ (pay_bound hX hr)
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      mul_nonneg (payment_nonneg _ _) (integral_nonneg fun z => ?_))
    unfold reached ind
    split <;> simp
  · obtain ⟨hr,he⟩ := hopt hj
    rw [← he,reward_parts h rfl hr,running_eq,Finset.sum_mul]
    refine le_trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (reached_mean h (finite_Iio _) rfl hr i.val)
        (payment_nonneg X i))) (pay_bound hX hr)

end Sharp.PS.Clip
