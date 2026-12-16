module

public import ProphetSecretary.Proofs.Games.SlotsJoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real ProbabilityTheory Filter
open scoped ENNReal NNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Slots
open Game

variable {G : Game} {ν : Law} {B K : ℝ} {m : ℕ}

theorem slots_succ (G : Game) (ν : Law) (m N : ℕ) :
    (G.slots m N ν).slots m 1 ν = G.slots m (N+1) ν := by
  have ha : Iio (1:ℕ) ∪ (fun i => 1+i) '' (G.slots m N ν).active =
      Iio (N+1) ∪ (fun i => N+1+i) '' G.active := by
    ext i
    simp only [slots, mem_union, mem_image,mem_Iio]
    constructor
    · rintro (hi|⟨j,hj,rfl⟩)
      · exact Or.inl (by omega)
      · rcases hj with hj|⟨k,hk,rfl⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨k,hk,by omega⟩
    · rintro (hi|⟨j,hj,rfl⟩)
      · by_cases hi' : i < 1
        · exact Or.inl hi'
        · exact Or.inr ⟨i-1,Or.inl (by omega),by omega⟩
      · exact Or.inr ⟨N+j,Or.inr ⟨j,hj,rfl⟩,by omega⟩
  have hl : (fun i => if i < 1 then maxLaw ((m : ℝ≥0∞)⁻¹ • ν)
        else (G.slots m N ν).law (i-1)) =
      (fun i => if i < N+1 then maxLaw ((m : ℝ≥0∞)⁻¹ • ν) else G.law (i-(N+1))) := by
    funext i
    simp only [slots]
    split_ifs <;> first | rfl | omega | congr 1; omega
  unfold slots at ha hl ⊢
  rw [ha, hl]

theorem scaled_succ (G : Game) (ν : Law) (hm : 1 ≤ m) (N : ℕ) :
    G.addStream (ENNReal.ofReal (((N+1:ℕ):ℝ)/m) • ν) =
      (G.addStream ((m:ℝ≥0∞)⁻¹ • ν)).addStream (ENNReal.ofReal ((N:ℝ)/m) • ν) := by
  have hm' : (0:ℝ) < m := by positivity
  have he : ENNReal.ofReal (((N+1:ℕ):ℝ)/m) = (m:ℝ≥0∞)⁻¹ + ENNReal.ofReal ((N:ℝ)/m) := by
    rw [Nat.cast_add,Nat.cast_one,add_div,ENNReal.ofReal_add (by positivity) (by positivity),
      add_comm,ENNReal.ofReal_div_of_pos hm']
    simp
  simp only [addStream,he,add_smul,add_assoc]

/-- First direction of Lemma lem:slots in ps/limits.tex. Add the slots one at a time.
The common background at each step includes the slots already exposed.
All added points are read as stream marks by the copied policy, at a
loss of at most the collision probability times the payoff bound. -/
theorem forward (h : G.bounded B) (hν : positiveMarks ν B) (hb : G.bonus = 0)
    (hK : B + G.J ≤ K) (hm : 1 ≤ m) (N : ℕ) :
    (G.addStream (ENNReal.ofReal ((N:ℝ)/m) • ν)).V ≤
      (G.slots m N ν).V + K * (N * (ν.real univ/m)^2/2) := by
  induction N generalizing G with
  | zero =>
    simp [slots_zero,addStream]
  | succ N ih =>
    let M := (m:ℝ≥0∞)⁻¹ • ν
    have hM : positiveMarks M B := hν.smul (ENNReal.inv_lt_top.mpr (by positivity))
    have hG := bounded_addStream h hM
    have hN := bounded_slots h hν hm N
    have h1 := V_le_of_compare (stream_to_slots (bounded_addStream hN hM)
      (bounded_slots hN hν hm 1) hb hK (one_slot_coupling hN hν hm))
    rw [slots_succ] at h1
    rw [scaled_succ G ν hm N]
    refine (ih hG hb hK).trans ?_
    have he : (G.addStream M).slots m N ν = (G.slots m N ν).addStream M := rfl
    rw [he,Nat.cast_succ]
    linarith

theorem online_of_reverse (h : G.bounded B) (hb : G.bonus = 0) (hν : positiveMarks ν B)
    (hK : B + G.J ≤ K)
    (hsim : ∀ (m N : ℕ), 1 ≤ m → 0 < N → N ≤ m → error K (ν.real univ) m < B →
      let S := G.addStream (ENNReal.ofReal ((N:ℝ)/m) • ν)
      let L := G.slots m N ν
      let θ := ν.real univ/m
      compare L S K (additional N θ + collision N θ)) :
    online_bound G ν K := by
  intro m N hm hN
  have hk := (add_nonneg h.1 h.2.1).trans hK
  have hS := bounded_addStream h (hν.smul (r:=ENNReal.ofReal ((N:ℝ)/m)) ENNReal.ofReal_lt_top)
  have hL := bounded_slots h hν hm N
  by_cases he : B ≤ error K (ν.real univ) m
  · exact (V_diff_le hS hL rfl hb hb).trans he
  by_cases h0 : N = 0
  · subst N
    simp only [slots_zero, Nat.cast_zero,zero_div,ENNReal.ofReal_zero,zero_smul,addStream,add_zero,
      sub_self,abs_zero]
    unfold error
    have := measureReal_nonneg (μ:=ν) (s:=univ)
    positivity
  have hls := hsim m N hm (Nat.pos_of_ne_zero h0) hN (lt_of_not_ge he)
  rw [abs_sub_le_iff]
  constructor
  · refine (sub_le_iff_le_add'.mpr (forward h hν hb hK hm N)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hk
    have := measureReal_nonneg (μ:=ν) (s:=univ)
    exact (le_add_of_nonneg_left (additional_nonneg N (ν.real univ/m))).trans
      (total_error_le hm hN this)
  · exact (sub_le_iff_le_add'.mpr (V_le_of_compare hls)).trans
      (mul_le_mul_of_nonneg_left (discrepancy_le hm hN measureReal_nonneg) hk)

end Sharp.PS.Slots
