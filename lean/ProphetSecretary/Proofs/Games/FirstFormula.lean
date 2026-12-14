module

public import ProphetSecretary.Proofs.Games.FirstWait
public import ProphetSecretary.Proofs.Games.FirstLabel
public import ProphetSecretary.Proofs.Games.FirstStream
public import ProphetSecretary.Proofs.Games.ClipDone
import Mathlib.Tactic.Ring

/-! Accounting for the first-positive rule in ps/cap.tex, Lemma lem:first.
The selection events for distinct labels are disjoint, so the integral
over their union gives the series of label contributions. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.First
open Game

variable {G : Game} {B : ℝ} {S : Set ℕ} {s : ℝ} {E : Normal}

private theorem play_positive (G : Game) (z : ℝ × Sample) :
    G.play firstPositive z = expiry ∨ 0 < amount (G.play firstPositive z) := by
  unfold play first
  split_ifs with h
  · exact Or.inr h.exists.choose_spec.1.2
  · exact Or.inl rfl

theorem amount_parts (h : G.bounded B) (hf : G.finiteCount) (hS : G.active = S) (d : ℝ) :
    let a := fun z => G.play firstPositive z
    (∫ z, amount (a z) ∂uniform.prod G.sample) - d =
      (∫ z, if source (a z) = 0 ∧ 0 < amount (a z) then amount (a z)-d else 0
        ∂uniform.prod G.sample) +
      (∑' i : S, ∫ z, if source (a z) = i.val+1 then amount (a z)-d else 0
        ∂uniform.prod G.sample) -
      d * prob (uniform.prod G.sample) (fun z => a z = expiry) := by
  intro a
  have := sample_prob h
  have hl := legal_firstPositive h hf
  let μ := uniform.prod G.sample
  let f := fun z => amount (a z)-d
  let T := {z | source (a z) = 0 ∧ 0 < amount (a z)}
  let A (i : S) := {z | source (a z) = i.val+1}
  let D := {z | a z = expiry}
  have hm : Measurable a := hl.1
  have hT : MeasurableSet T := (measurableSet_eq_fun hm.snd.fst measurable_const).inter
    (measurableSet_lt measurable_const hm.snd.snd)
  have hA (i : S) : MeasurableSet (A i) := measurableSet_eq_fun hm.snd.fst measurable_const
  have hD : MeasurableSet D := measurableSet_eq_fun hm measurable_const
  have hdis : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij (Subtype.ext (Nat.succ.inj (Eq.trans (Eq.symm hi) hj)))
  have hi : Integrable f μ := (Clip.integrable_amount h hl).sub (integrable_const d)
  have hsub : (∫ z, amount (a z) ∂uniform.prod G.sample) - d = ∫ z, f z ∂μ := by
    unfold f μ
    rw [integral_sub (Clip.integrable_amount h hl) (integrable_const d),integral_const,
      probReal_univ,one_smul]
  have hp (z : ℝ × Sample) :
      f z = T.indicator f z + (⋃ i, A i).indicator f z - D.indicator (fun _ => d) z := by
    rcases play_positive G z with he|he
    · change a z = expiry at he
      simp [T,A,D,he,f,source,amount,expiry,Set.indicator]
    change 0 < amount (a z) at he
    have hn : a z ≠ expiry := fun h' => he.ne (congrArg amount h').symm
    rw [indicator_of_notMem (show z ∉ D from hn),sub_zero]
    by_cases hz : source (a z) = 0
    · have hnot : z ∉ ⋃ i, A i := by simp [A,hz]
      rw [indicator_of_mem (show z ∈ T from ⟨hz,he⟩),indicator_of_notMem hnot,add_zero]
    · have ha : z ∈ ⋃ i, A i := by
        have hem : a z ∈ G.events z.2 := (G.play_mem_or_expiry _ z).resolve_right hn
        rcases hem with ⟨i,hi,hi'⟩|⟨p,hp,hp'⟩
        · exact mem_iUnion.mpr ⟨⟨i,hS ▸ hi⟩,congrArg source hi'.symm⟩
        · exact (hz (congrArg source hp'.symm)).elim
      rw [indicator_of_notMem (show z ∉ T from fun h' => hz h'.1),indicator_of_mem ha,zero_add]
  rw [hsub]
  calc
    _ = ∫ z, T.indicator f z + (⋃ i, A i).indicator f z - D.indicator (fun _ => d) z ∂μ :=
      integral_congr_ae (.of_forall hp)
    _ = _ := by
      have ha := MeasurableSet.iUnion hA
      have hi' : Integrable (fun z => T.indicator f z + (⋃ i, A i).indicator f z) μ :=
        (hi.indicator hT).add (hi.indicator ha)
      rw [integral_sub hi' ((integrable_const _).indicator hD),
        integral_add (hi.indicator hT) (hi.indicator ha), integral_indicator ha,
        integral_iUnion hA hdis hi.integrableOn,integral_indicator hD,setIntegral_const,
        smul_eq_mul,mul_comm _ d]
      simp_rw [← integral_indicator (hA _)]
      simp only [Set.indicator,T,A,D,f,μ,prob,mem_ofPred_eq]

theorem formula (h : E.G.finiteUnit) (hS : S ⊆ E.G.active) (hs : s ∈ Ioc (0:ℝ) 1)
    (hd : 0 ≤ E.d) (hν : ∀ᵐ y ∂E.G.ν, E.d ≤ y)
    (hl : ∀ i ∈ S, E.pᵢ i < 1 ∧ ∀ᵐ y ∂E.G.law i, y = 0 ∨ E.d ≤ y) :
    let F := E.G.subset S s
    F.value firstPositive - E.d = (E.generating S s 1)⁻¹ * (E.B S s - E.d) := by
  intro F
  obtain ⟨B,hB⟩ := h.1.1
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have hb : F.bounded B := bounded_subset hB S hs'
  have hf : F.finiteCount := (E.G.intensity_subset S hs' _).trans_lt h.2.2
  have ha : F.active = S := inter_eq_right.mpr hS
  have hj : F.J = s := by change s*E.G.J = s; rw [h.2.1,mul_one]
  have hsum : (∑' i : S, ∫ z, if source (F.play firstPositive z) = i.val+1 then
      amount (F.play firstPositive z)-E.d else 0 ∂uniform.prod F.sample) =
      (E.generating S s 1)⁻¹ * ∑' i : S, E.odds i * (E.mean i - E.d) *
        (∫ z in (0:ℝ)..1, E.generating (S \ {i.val}) s z) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun i => label_excess h hS hs hl i.property
  rw [Clip.reward_parts hb h.1.2.1 (legal_firstPositive hb hf),hj,
    add_comm,add_sub_assoc,amount_parts hb hf ha,hsum,stream_excess h hS hs hd hν hl,
    elapsed_eq h hS hs hl,expiry_eq h hS hs hl,Normal.B]
  ring

end Sharp.PS.First
