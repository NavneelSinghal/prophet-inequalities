module

public import ProphetSecretary.Proofs.FO.Fast
public import ProphetSecretary.Proofs.FO.Arrival
public import ProphetSecretary.Proofs.FO.Speeds

/-! Regular offers and the three ranges of speeds, free-order.tex:620–661. -/

@[expose] public section
noncomputable section
open Real Set

namespace Sharp.FO.Finish

variable {n : ℕ} {a L : Fin n → ℝ} {X : Family n}

lemma q_lower (hn : 0 < (n:ℝ)) (ha : Speeds a) : 1/(n:ℝ) ≤ q a := by
  have h : 0 ≤ ∑ i, ((n:ℝ)*a i - 1)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq, mul_pow, one_pow, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← mul_assoc, ← Finset.mul_sum, ha.2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  rw [div_le_iff₀ hn]
  apply (mul_le_mul_iff_right₀ hn).mp
  unfold q
  linarith

def Reweighted (a L : Fin n → ℝ) :=
  ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → (∀ i j, a i < a j → w i ≤ w j) →
    sSup (range L) - 1 ≤ 0.0000001/n + (∑ i, a i*w i*(L i-1))/(∑ i, a i*w i)

lemma mean_bound (hn : 2 ≤ (n:ℝ)) (ha : Speeds a) (hr : Reweighted a L)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (ho : ∀ i j, a i < a j → w i ≤ w j)
    (M : ℝ) (hm : ∀ i, w i ≤ M)
    (he : (∑ i, a i*w i*(L i-1))*(n:ℝ) ≤ -(8/13)*0.000001*M) :
    sSup (range L) + 16*(3/(10^8 * (n:ℝ))) ≤ 1 := by
  let : Nonempty (Fin n) := ⟨⟨0, by exact_mod_cast (show (0:ℝ) < n by linarith)⟩⟩
  have hn' : 0 < (n:ℝ) := by linarith
  have hp : 0 < ∑ i, a i*w i := Finset.sum_pos
    (fun i _ => mul_pos (ha.1 i) (hw i)) Finset.univ_nonempty
  have hh : ∑ i, a i*w i ≤ M := by
    refine le_trans (Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (hm i) (ha.1 i).le)) ?_
    rw [← Finset.sum_mul,ha.2,one_mul]
  have hu : (∑ i, a i*w i*(L i-1))/(∑ i, a i*w i) ≤ -(8/13)*0.000001/n := by
    rw [div_le_div_iff₀ hp hn']
    linarith
  have h := (hr w hw ho).trans (add_le_add le_rfl hu)
  field_simp at h ⊢
  linarith

lemma small_bound (hn : 2 ≤ (n:ℝ)) (ha : Speeds a) (hr : Reweighted a L)
    (hq : q a ≤ 0.01)
    (he : (∑ i, a i * (L i - 1)/(1-1.45*a i)) < -0.0001*q a) :
    sSup (range L) + 16*(3/(10^8 * (n:ℝ))) ≤ 1 := by
  let w := fun i => 1/(1-1.45*a i)
  have hd i : 0.855 ≤ 1-1.45*a i := by linarith [Loss.speed_bound hq i]
  have hp i : 0 < 1-1.45*a i := by linarith [hd i]
  have hn' : 0 < (n:ℝ) := by linarith
  apply mean_bound hn ha hr w (fun i => one_div_pos.mpr (hp i))
    (fun i j h => one_div_le_one_div_of_le (hp j) (by linarith))
    (1/0.855) (fun i => one_div_le_one_div_of_le (by norm_num) (hd i))
  have h (i : Fin n) : a i*w i*(L i-1) = a i*(L i-1)/(1-1.45*a i) := by
    unfold w
    ring
  simp only [h]
  linarith [mul_lt_mul_of_pos_right he hn', (div_le_iff₀ hn').mp (q_lower hn' ha)]

lemma distinguished_bound (hn : 2 ≤ (n:ℝ)) (ha : Speeds a) (hr : Reweighted a L)
    (k : Fin n) (hk : ∀ i, a i ≤ a k)
    (B : ℝ) (hb : B ∈ Icc (2*a k) 12)
    (he : (1+B)*a k*(L k-1) +
      (∑ i ∈ Finset.univ.erase k, (1+2*a i)*a i*(L i-1)) < -0.000004) :
    sSup (range L) + 16*(3/(10^8 * (n:ℝ))) ≤ 1 := by
  let w := fun i => if i = k then 1+B else 1+2*a i
  have hw (i : Fin n) : 0 < w i := by
    unfold w
    split <;> linarith [hb.1,ha.1 i,ha.1 k]
  have ho (i j : Fin n) (h : a i < a j) : w i ≤ w j := by
    have hi : i ≠ k := fun hi => h.not_ge (hi.symm ▸ hk j)
    unfold w
    rw [ite_eq_right hi]
    split <;> linarith [hb.1,hk i]
  have hm (i : Fin n) : w i ≤ 13 := by
    unfold w
    split <;> linarith [hb.1,hb.2,hk i]
  apply mean_bound hn ha hr w hw ho 13 hm
  have h : (∑ i, a i*w i*(L i-1)) < -0.000004 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    apply lt_of_eq_of_lt _ he
    congr 1
    · simp [w,mul_comm]
    · apply Finset.sum_congr rfl
      intro i hi
      simp only [w, ite_eq_right (Finset.mem_erase.mp hi).1]
      ring
  linarith [mul_lt_mul_of_pos_right h (show 0 < (n:ℝ) by linarith)]

theorem regular_lower (hX : Regular X) (hg : root ∈ Ioo (0.74544032:ℝ) 0.74544034)
    (hs : ∀ a : Fin n → ℝ, Speeds a → q a ≤ 0.01 →
      (∑ i, a i * (load X root a i - 1) / (1 - 1.45*a i)) < -0.0001*q a)
    (hb : ∀ a : Fin n → ℝ, Speeds a → 0.01 ≤ q a →
      ∀ k : Fin n, (∀ i, a i ≤ a k) → a k ≤ 0.802 →
      ∃ B ∈ Icc (2*a k) 12, (1+B)*a k*(load X root a k-1) +
        (∑ i ∈ Finset.univ.erase k, (1+2*a i)*a i*(load X root a i-1)) < -0.000004) :
    root + 3/(10^8 * (n:ℝ)) ≤ freeOrder X / prophet X := by
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast hX.1
  have hn' : 0 < (n:ℝ) := by linarith
  have hg' : root ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hg.1],by linarith [hg.2]⟩
  obtain ⟨a,ha,_,ho,hr⟩ := Choice.speeds X hX root (0.0000001/n) hg' (by positivity)
  let L := load X root a
  let : Nonempty (Fin n) := ⟨⟨0, hX.2.1.1⟩⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have hk' (i : Fin n) : a i ≤ a k := hk i (Finset.mem_univ _)
  let ε := 3/(10^8 * (n:ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 0.000000015 := by
    rw [show ε = 3/(10^8 * (n:ℝ)) from rfl, div_le_iff₀ (by positivity)]
    linarith
  have hl : sSup (range L) + 16*ε ≤ 1 := by
    rcases le_total 0.802 (a k) with hd | hd
    · have htop : sSup (range L) ≤ L k := by
        apply csSup_le (range_nonempty _)
        rintro _ ⟨i,rfl⟩
        exact (ho i k).mpr (hk' i)
      have hfast : L k < 0.998 :=
        fastest hX ha ⟨hg'.1,by linarith [hg.2]⟩ k hd
      linarith
    rcases le_total (q a) 0.01 with hq | hq
    · exact small_bound hn ha hr hq (hs a ha hq)
    obtain ⟨B,hB,he⟩ := hb a ha hq k hk' hd
    exact distinguished_bound hn ha hr k hk' B hB he
  have h₃ : root + ε ≤ 3/4 := by linarith [hg.2]
  rw [le_div_iff₀ hX.2.1.2.2]
  apply Arrival.arrival X hX (root + ε) ⟨by linarith [hg'.1], by linarith⟩ a ha
  intro i
  have hi : L i ≤ sSup (range L) := le_csSup (finite_range L).bddAbove ⟨i,rfl⟩
  refine (load_increase hX ha hg' (by linarith : root ≤ root+ε) h₃ i).trans ?_
  change L i + 16*(root+ε-root) ≤ 1
  linarith

end Sharp.FO.Finish
