module

public import ProphetSecretary.Proofs.FO.SmallConcaveCheck
public import ProphetSecretary.Proofs.FO.SmallFast

/-! Transfer the shape checks on the packed tables to the original
numerator and cell definitions. -/
@[expose] public section
namespace Sharp.FO.Small

namespace Seq
lemma fastF_eq {j : ℕ} (hj : j < last) : fastF j = F j := by
  rw [fastF,F,fastRowR_eq hj.le,fastExpLo_eq hj]

lemma fastF₂_eq {j : ℕ} (hj : j < last) : fastF₂ j = F₂ j := by
  rw [fastF₂,F₂,fastRowR_eq hj.le,fastExpLo_eq hj.le]

lemma test_eq {f g : ℕ → ℤ} {j b : ℕ} (hh : ∀ i < last, f i = g i)
    (hj : j+2 < last) (h : test f b j) :
    if j < b then g j + g (j+2) ≤ 2*g (j+1) else 2*g (j+1) ≤ g j + g (j+2) := by
  rw [test,hh j (by omega),hh _ hj,hh _ (by omega)] at h
  split at h <;> simp_all

lemma first {j : ℕ} (hj : j+2 < last) :
    if j < 3092 then F j + F (j+2) ≤ 2*F (j+1) else 2*F (j+1) ≤ F j + F (j+2) :=
  test_eq (fun _ h => fastF_eq h) hj (seconds hj).1

lemma second {j : ℕ} (hj : j+2 < last) :
    if j < 3097 then F₂ j + F₂ (j+2) ≤ 2*F₂ (j+1) else 2*F₂ (j+1) ≤ F₂ j + F₂ (j+2) :=
  test_eq (fun _ h => fastF₂_eq h) hj (seconds hj).2
end Seq

theorem F_conc : Conc F 0 3092 := by
  intro j _ hj
  simpa only [ite_eq_left (show j < 3092 by omega)] using
    Seq.first (j := j) (by unfold last; omega)

theorem F_conv : Conc (-F) 3092 4095 := by
  intro j hj hj'
  have h := Seq.first (j := j) (by unfold last; omega)
  rw [ite_eq_right hj.not_gt] at h
  simp only [Pi.neg_apply]
  linarith

theorem F₂_conc : Conc F₂ 0 3097 := by
  intro j _ hj
  simpa only [ite_eq_left (show j < 3097 by omega)] using
    Seq.second (j := j) (by unfold last; omega)

theorem F₂_conv : Conc (-F₂) 3097 4095 := by
  intro j hj hj'
  have h := Seq.second (j := j) (by unfold last; omega)
  rw [ite_eq_right hj.not_gt] at h
  simp only [Pi.neg_apply]
  linarith

theorem rowR_anti (a b : ℕ) (ha : 275 ≤ a) (hab : a ≤ b) (hb : b < last) :
    rowR b ≤ rowR a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have h := Seq.decreasing (ha.trans hab) hb
    rw [fastRowR_eq hb.le,fastRowR_eq (by omega)] at h
    exact h.trans (ih (by omega))

theorem F_tangent {i j : ℕ} (h : i ≤ j) (hj : 0 < j) (hu : j ≤ 3092) :
    F i ≤ F j - ((j:ℤ)-i)*(F j - F (j-1)) :=
  F_conc.tangent (Nat.zero_le i) h hj hu

end Sharp.FO.Small
