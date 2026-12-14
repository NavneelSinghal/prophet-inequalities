module

public import ProphetSecretary.Proofs.IID.BellmanCost
import Mathlib.Tactic.Linarith

/-! Compare the payment plus the accumulated stream integral with
the budget for the given anchor time. The threshold attains equality. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Ranked
open Game

variable {I : Ranked} {s t u : ℝ} {v w : ℝ → ℝ} {q : Bool}
    {r : Policy} {b : Batch} {e : Event}

def reserve (I : Ranked) (v w : ℝ → ℝ) (s : ℝ) (q : Bool)
    (r : Policy) (u t : ℝ) (b : Batch) :=
  if q then I.budget v w s (I.pre r u b) t else v s

private theorem terminal (h : I.equations v w) (hs : s ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (hb : Sound b t)
    (he : e = stop r u (I.scene q t b))
    (ha : e = expiry ∨ (source e = 0 ∧ e.1 ∈ Ioo (0:ℝ) 1 ∧ e.1 ≠ t)) :
    let C := I.quote v w s q t
    elapsed e ∈ Icc (0:ℝ) 1 ∧ elapsed e ≠ t ∧
    amount e - gain C e ≤ C (elapsed e) ∧
    (r = I.rule v w s q → amount e - gain C e = C (elapsed e)) := by
  rcases ha with rfl|⟨he0,het,hen⟩
  · have hh : ¬(q = true ∧ (1:ℝ) < t) := fun hx => ht.2.asymm hx.2
    have hc : I.quote v w s q t 1 = 0 := by
      rw [quote_eq (right_mem_Icc.mpr zero_le_one),priceAt,ite_eq_right hh]
      simp [vt,h.1]
    have hel : elapsed expiry = 1 := by norm_num [elapsed,expiry]
    simp [gain,amount,hel,hc,show expiry.2.2 = 0 from rfl,ht.2.ne']
  have he' : e ≠ expiry := by
    intro he'
    have h' := het.2
    rw [he'] at h'
    norm_num [expiry] at h'
  rw [show elapsed e = e.1 from min_eq_right het.2.le]
  refine ⟨⟨het.1.le,het.2.le⟩,hen,?_,?_⟩
  · rw [gain,ite_eq_left ⟨he0,he'⟩]
    exact sub_le_comm.mp (le_max_left _ _)
  · intro hreq
    have hac := (scene_stop_cases hb ht he).2.1 he'
    rw [hreq] at hac
    have hc := (rule_stream I v w hs q t u b e.1 (amount e) het hen).mp (by
      rwa [show (e.1,0,amount e) = e by rw [← he0]; rfl])
    rw [gain,ite_eq_left ⟨he0,he'⟩,pos,max_eq_left (sub_nonneg.mpr hc),sub_sub_cancel]

theorem path_bound (h : I.equations v w) (hs : s ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (hb : Sound b t)
    (he : e = stop r u (I.scene q t b)) :
    let C := I.quote v w s q t
    let R := I.reserve v w s q r u t b
    amount e + I.cost s C (elapsed e) ≤ R + gain C e ∧
    (r = I.rule v w s q → amount e + I.cost s C (elapsed e) = R + gain C e) := by
  obtain ⟨hcases,haccept,hfirst⟩ := scene_stop_cases hb ht he
  by_cases ha : q = true ∧ e = (t,1,I.d)
  · rcases ha with ⟨rfl,rfl⟩
    have hp : ¬I.pre r u b < t := by
      rw [before_iff hb ht le_rfl,← he]
      exact lt_irrefl _
    have hne : (t,1,I.d) ≠ expiry := by simp [expiry]
    have hcost := cost_split h hs ht true (Ioo_subset_Icc_self ht)
    simp only [elapsed,min_eq_right ht.2.le,reserve,budget,ite_true,ite_eq_right hp,hcost,
      min_self,sub_self,add_zero,gain,source,one_ne_zero,false_and,ite_false,amount]
    refine ⟨add_le_add_left (le_max_left _ _) _,fun hreq => ?_⟩
    have he' := haccept hne
    rw [hreq] at he'
    rw [max_eq_left ((rule_anchor _ _ _ _ _ _ ht).mp he')]
  have hstream := hcases.imp_right (fun hc => hc.resolve_left ha)
  obtain ⟨hel,hne,hbnd,heq⟩ := terminal h hs ht hb he hstream
  rw [quote_eq hel] at hbnd heq
  have hc := cost_split h hs ht q hel
  dsimp only
  rw [hc,reserve]
  cases q with
  | false =>
    simp only [priceAt,Bool.false_eq_true,false_and,ite_false] at hbnd heq ⊢
    rw [K_zero,zero_add,show vt v s 0 = v s by simp [vt]]
    exact ⟨by linarith only [hbnd],fun hr => by linarith only [heq hr]⟩
  | true =>
    have hp : I.pre r u b < t ↔ elapsed e < t := by
      rw [before_iff hb ht le_rfl,← he,elapsed,min_lt_iff,or_iff_right ht.2.not_gt]
    simp only [priceAt,ite_true,true_and,budget,hp] at hbnd heq ⊢
    by_cases hlt : elapsed e < t
    · have hp' : I.pre r u b = elapsed e := by
        have hlt' := (before_iff hb ht le_rfl I r u).mp (hp.mpr hlt)
        rw [pre_eq hb ht hlt',← he,elapsed,min_eq_right (by rw [he]; exact (hlt'.trans ht.2).le)]
      rw [ite_eq_left hlt,hp',min_eq_right hlt.le] 
      rw [ite_eq_left hlt] at hbnd heq
      exact ⟨by linarith only [hbnd],fun hr => by linarith only [heq hr]⟩
    · have hlt' := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      rw [ite_eq_right hlt,min_eq_left hlt'.le]
      rw [ite_eq_right hlt] at hbnd heq
      refine ⟨by linarith only [hbnd,le_max_right I.d (vt v s t)],fun hr => ?_⟩
      have hh : ¬ vt v s t ≤ I.d := by
        intro hh
        have hx := lt_of_lt_of_le hlt' (min_le_right 1 e.1)
        apply hx.not_ge
        apply hfirst rfl
        rw [hr]
        exact (rule_anchor _ _ _ _ _ _ ht).mpr hh
      rw [max_eq_right (le_of_not_ge hh)]
      linarith only [heq hr]

end Sharp.IID.Ranked
