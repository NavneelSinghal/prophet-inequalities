module

public import ProphetSecretary.Proofs.FO.SmallEnvelopeNodes

/-! Scale conversions for the plain and weighted trapezoids of small.py
and for the two rational endpoint comparisons in the score. -/

@[expose] public section
noncomputable section
namespace Sharp.FO.Small.Env

variable {a data best : ℕ}

lemma area_eq (data best i : ℕ) :
    (node N (i+1)-node N i) * (w data best i + w data best (i+1)) =
      (area data best i:ℝ) / (S:ℝ)^2 := by
  rw [node_scaled,node_scaled,w,w,← sub_div,← add_div,area,Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub (node_mono (Nat.le_succ i)),div_mul_div_comm,pow_two]

lemma plain_eq (data best : ℕ) :
    trap N (node N) (w data best) (0.74544034*1.45*0) =
      (total (area data best) N:ℝ) / (2*(S:ℝ)^2) := by
  rw [trap,total_sum,Nat.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [area_eq]
  ring

lemma denominator_pos {i : ℕ} (hi : i < N) : 0 < 200*S^2 - 29*gHi*nodeInt (i+1) :=
  Nat.sub_pos_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left _ (node_le hi))
    (by decide : 29*gHi*S < 200*S^2))

lemma weighted_cell (data best i : ℕ) (hi : i < N) :
    (area data best i:ℝ) / (S:ℝ)^2 /
      (2*(1-0.74544034*1.45*0.1*node N (i+1))) ≤ (weighted data best i:ℝ)/S := by
  have hh := ceilDiv_bound (100*S*area data best i) _ (denominator_pos hi)
  have he : 29*gHi*nodeInt (i+1) ≤ 200*S^2 := Nat.le_of_lt (Nat.lt_of_sub_pos
    (denominator_pos hi))
  rw [Nat.cast_sub he] at hh
  have hd : 0 < 2*(1-0.74544034*1.45*0.1*node N (i+1)) := by
    linarith [(node_mem (by decide : 0 < N) hi).2]
  rw [div_le_div_iff₀ hd Spos,node_scaled]
  change ((100*S*area data best i:ℕ):ℝ) ≤ (weighted data best i:ℝ) * _ at hh
  generalize area data best i = A, weighted data best i = W, nodeInt (i+1) = t at hh ⊢
  norm_num [S,gHi] at hh ⊢
  linarith only [hh]

lemma weighted_bound (data best : ℕ) :
    trap N (node N) (w data best) (0.74544034*1.45*0.1) ≤
      (total (weighted data best) N:ℝ) / S := by
  rw [trap,total_sum,Nat.cast_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [area_eq]
  exact weighted_cell data best i (Finset.mem_range.mp hi)

lemma plain_score {A t : ℕ} (h : L*target*2*S + P*A ≤ (L*t+C*S)*2*S) :
    0.21548271207093034812 - (t:ℝ)/S +
      score ((A:ℝ)/(2*(S:ℝ)^2)) 0 ≤ -0.00056 := by
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  unfold L P C target integral at hh
  push_cast at hh
  norm_num [S,score] at hh ⊢
  linarith only [hh]

lemma weighted_score {A t : ℕ} {x : ℝ} (h : 171*L*target + 200*P*A ≤ 171*L*t + 200*C*S)
    (hx : x ≤ (A:ℝ)/S) :
    0.21548271207093034812 - (t:ℝ)/S + score x 0.1 ≤ -0.00056 := by
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  unfold L P C target integral at hh
  push_cast at hh
  norm_num [S,score] at hh hx ⊢
  linarith only [hh,hx]

lemma endpoints (hc : numerical a data best = true)
    (y : ℝ) (hy : y ∈ ({0,0.1} : Set ℝ)) :
    0.21548271207093034812 - edge N a +
      score (trap N (node N) (w data best) (0.74544034*1.45*y)) y ≤ -0.00056 := by
  rw [numerical,decide_eq_true_eq] at hc
  rw [eps_scaled]
  rcases (show y = 0 ∨ y = 0.1 from hy) with rfl | rfl
  · rw [plain_eq]
    exact plain_score hc.1
  · exact weighted_score hc.2 (weighted_bound data best)

end Sharp.FO.Small.Env
