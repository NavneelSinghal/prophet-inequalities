module

public import ProphetSecretary.Proofs.Games.WindowData
public import ProphetSecretary.Proofs.Games.FlowComparison
public import ProphetSecretary.Proofs.Games.FlowEquation
import all ProphetSecretary.Proofs.Prices.ApproxTailValue
import all ProphetSecretary.Proofs.Prices.ApproxRelabel
import Mathlib.Tactic.Linarith

/-! For the finite game of win.tex 1151–1194 first remove the tail
maximum. Relabelling the distinguished offer then gives precisely
the retained prefix with slots for the original stream. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Window
open Game Prices

variable {E : Normal} {n i : ℕ}

private theorem remove (G : Game) {B : ℝ} (h : G.bounded B) (hb : G.bonus = 0)
    (hJ : 0 < G.J) (hz : G.ν {0} = 0) (ha : i ∈ G.active) :
    G.V ≤ (G.without (i+1)).V + (1 - (G.law i).real {0}) * B := by
  obtain ⟨ho,hu⟩ := h.2.2.1 i ha
  have := ho.1
  let D := G.change i (Measure.dirac 0)
  have hd : D.bounded B := Prophet.bounded_change h _
    ⟨inferInstance,by simp,integrable_dirac (by simp)⟩ (by simpa using h.1)
  have he : Trial.Shift G D (i+1) (Measure.dirac 0) (G.law i) 1 := by
    refine ⟨rfl,rfl,?_,fun _ => rfl,?_⟩
    · exact fun j hj => Function.update_of_ne (show j ≠ i by omega) _ _
    · simp [Game.marks,D,change,add_comm]
  have hv := Floor.label_gain ⟨⟨B,h⟩,hb,hz⟩ ⟨⟨B,hd⟩,hb,hz⟩ hJ
    (integrable_dirac (f:=id) (by simp)) ho.2.2 ha he
  have hdv : D.V = (G.without (i+1)).V := by
    rw [Floor.Dummy.V_eq (i:=i) hd hb hJ (by simp [D,change])]
    exact Trial.equivalent_V rfl rfl rfl rfl fun j hj =>
      Function.update_of_ne (show j ≠ i from fun e => hj.2 (congrArg Nat.succ e)) _ _
  rw [integral_dirac,(Cal.A_zero h hb _).1,hdv] at hv
  have hi : (∫ x, G.A (i+1) x ∂G.law i) ≤ (1 - (G.law i).real {0}) * B := by
    have heq : (∫ x, (Ioi (0:ℝ)).indicator (fun _ => B) x ∂G.law i) =
        (1 - (G.law i).real {0}) * B := by
      rw [integral_indicator_const _ measurableSet_Ioi,smul_eq_mul,Approx.atom_zero ho,
        sub_sub_cancel]
    rw [← heq]
    refine integral_mono_of_nonneg ?_ ((integrable_const B).indicator measurableSet_Ioi) ?_
    · filter_upwards with x
      simp only [Game.A,intervalIntegral.integral_of_le zero_le_one]
      exact integral_nonneg fun w => integral_nonneg fun t => by unfold ind; split <;> simp [pos]
    · filter_upwards [ho.2.1,hu] with x hx hxb
      rcases hx.eq_or_lt with rfl|hp
      · rw [indicator_of_notMem self_notMem_Ioi,(Cal.A_zero h hb _).1]
      · rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from hp)]
        exact (Approx.gain_bound h hb _ hx).trans hxb
  linarith

private def prefixGame (E : Normal) (n : ℕ) :=
  {E.G with active := E.G.active ∩ Iic n, ν := 0}

private theorem prefix_bound (h : E.valid) (n : ℕ) : (prefixGame E n).bounded E.G.V := by
  have hB := Area.bound h
  have hh := bounded_J (bounded_subset hB (Iic n) (left_mem_Icc.mpr zero_le_one)) hB.2.1
  simpa [Game.subset,prefixGame] using hh

private def retained (E : Normal) (n : ℕ) :=
  (prefixGame E n).slots n n E.G.ν

private def rename (n : ℕ) := (Equiv.swap n (principal n)).toEmbedding

private theorem rename_slots (hi : i < n) : rename n i = i :=
  Equiv.swap_apply_of_ne_of_ne hi.ne (by unfold principal; omega)

private theorem rename_old {k : ℕ} (hk : k ∈ E.ordinary.active ∩ Iic n) :
    rename n (n+k) = n+k := by
  have hk₀ : k ≠ 0 := fun h => Approx.no_zero E (h ▸ hk.1)
  have hl : k ≤ n := hk.2
  exact Equiv.swap_apply_of_ne_of_ne (by omega) (by unfold principal; omega)

private theorem old (h : E.valid) {k : ℕ} :
    k ∈ E.G.active ∩ Iic n ↔ k = 0 ∨ k ∈ E.ordinary.active ∩ Iic n := by
  by_cases hk : k = 0
  · simp [hk,Area.active h]
  · simp [Normal.ordinary,Game.without,hk]


private theorem back (n : ℕ) : rename n (principal n) = n := Equiv.swap_apply_right _ _

private theorem active_eq (h : E.valid) (n : ℕ) :
    rename n '' ((full E n).without (n+1)).active = (retained E n).active := by
  ext i
  constructor
  · rintro ⟨j,⟨hj,hj'⟩,rfl⟩
    rcases hj with rfl | (hlt | ⟨k,hk,rfl⟩)
    · rw [back]
      exact Or.inr ⟨0,⟨Area.active h,Nat.zero_le _⟩,Nat.add_zero _⟩
    · rw [rename_slots hlt]
      exact Or.inl hlt
    · rcases hk with rfl|hk
      · exact absurd rfl hj'
      · rw [rename_old hk]
        exact Or.inr ⟨k,⟨hk.1.1,hk.2⟩,rfl⟩
  · rintro (hi|⟨k,hk,rfl⟩)
    · have hh : i < n := hi
      exact ⟨i,⟨Or.inr (Or.inl hi),by omega⟩,rename_slots hi⟩
    · rcases (old h).mp hk with rfl|hk
      · refine ⟨principal n,⟨Or.inl rfl,?_⟩,back _⟩
        unfold principal; omega
      · have hk₀ : k ≠ 0 := fun he => Approx.no_zero E (he ▸ hk.1)
        exact ⟨n+k,⟨Or.inr (Or.inr ⟨k,Or.inr hk,rfl⟩),by omega⟩,rename_old hk⟩

private theorem law_eq (E : Normal) (n : ℕ) (i : ℕ)
    (hi : i ∈ ((full E n).without (n+1)).active) :
    ((full E n).without (n+1)).law i = (retained E n).law (rename n i) := by
  change (full E n).law i = ((prefixGame E n).slots n n E.G.ν).law (rename n i)
  rcases hi with ⟨(rfl|hi),hne⟩
  · rw [main_law,back]
    simpa [Normal.D,prefixGame] using ((prefixGame E n).slots_law E.G.ν n n 0).symm
  rw [other_law hi]
  change ((Approx.base E n).slots n n E.G.ν).law i = _
  rcases hi with hlt | ⟨k,hk,rfl⟩
  · rw [rename_slots hlt,((Approx.base E n).slots_prefix E.G.ν n n hlt).2,
      ((prefixGame E n).slots_prefix E.G.ν n n hlt).2]
  rcases hk with rfl|hk
  · exact absurd rfl hne
  · rw [rename_old hk,slots_law,slots_law]
    exact Function.update_of_ne (show k ≠ 0 from fun e => Approx.no_zero E (e ▸ hk.1)) _ _

private theorem value_eq (h : E.valid) (hn : 1 ≤ n) :
    ((full E n).without (n+1)).V = (retained E n).V := by
  have hb : E.G.bonus = 0 := h.1.1.2.1
  exact Approx.V_map (bounded_without (full_bound h hn) (n+1))
    (bounded_slots (prefix_bound h n) (Approx.positive h) hn n)
    hb hb rfl rfl rfl ((finite E n).subset (fun _ hi => hi.1)) (rename n)
    (active_eq h n) (law_eq E n)


private theorem finite_bound (h : E.valid) (hn : 1 ≤ n) :
    (full E n).V ≤ E.G.V + Slots.error (E.G.V+E.G.J) (E.G.ν.real univ) n +
      (1-((Approx.tail E n).sample.map (Approx.tail E n).M).real {0})*E.G.V := by
  have hb : E.G.bonus = 0 := h.1.1.2.1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn₀ : n ∈ (approx E n).active := Or.inr ⟨0,Or.inl rfl,rfl⟩
  have he : (full E n).law n = (Approx.tail E n).sample.map (Approx.tail E n).M := by
    rw [other_law hn₀]
    change ((Approx.base E n).slots n n E.G.ν).law n = _
    simpa [Approx.base] using ((Approx.base E n).slots_law E.G.ν n n 0)
  have hh := remove (full E n) (full_bound h hn) hb
    (show 0 < E.G.J from zero_lt_one.trans_eq h.2.1.symm) rfl (i := n) (Or.inr hn₀)
  rw [value_eq h hn,he] at hh
  refine hh.trans (add_le_add_left ?_ _)
  have hm : positiveMarks E.G.ν E.G.V := Approx.positive h
  have hv := Flow.reverse (Flow.finite_reverse Flow.first_equation)
    (prefix_bound h n) hb hm hn (le_refl n)
  rw [div_self hn'.ne',ENNReal.ofReal_one,one_smul] at hv
  have he' : (prefixGame E n).addStream E.G.ν =
      {E.G with active := E.G.active ∩ Iic n} := by
    simp [prefixGame,addStream]
  rw [he'] at hv
  exact hv.trans (add_le_add_left (V_active_mono (Area.bound h) inter_subset_left) _)

theorem online (h : E.valid) {r : ℝ} (hr : ∀ᶠ n in atTop, r ≤ (full E n).V) : r ≤ E.G.V := by
  have hd := ((tendsto_const_nhds (x := (1:ℝ))).sub (Approx.tail_none_limit h)).mul_const E.G.V
  have he := ((Slots.error_tendsto (E.G.V+E.G.J) (E.G.ν.real univ)).const_add E.G.V).add hd
  rw [sub_self,zero_mul,add_zero,add_zero] at he
  refine ge_of_tendsto he ?_
  filter_upwards [hr,eventually_ge_atTop 1] with n hl hn
  exact hl.trans (finite_bound h hn)

end Sharp.PS.Window
