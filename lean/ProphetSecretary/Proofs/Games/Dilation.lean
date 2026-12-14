module

public import ProphetSecretary.Proofs.Games.ThinOrder
public import ProphetSecretary.Proofs.Games.Duration

/-! On a longer horizon the rule sees the original game after thinning
the stream, but earns running reward for more time. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Thin
open Game
variable {G H : Game} {B p s t : ℝ} {r : Policy}

theorem compare (h : G.bounded B) (hH : H.bounded B)
    (ha : H.active = G.active) (hl : H.law = G.law)
    (hp : p ∈ Icc 0 1) (hν : H.ν = ENNReal.ofReal p • G.ν)
    (hb : H.bonus = G.bonus) (hr : H.Legal r) :
    H.value r + (G.J-H.J)*(∫ z, elapsed (H.play r z) ∂uniform.prod H.sample) ≤ G.V := by
  obtain ⟨ρ,hρ,hm,hn,he⟩ := ordered_coupling h hH ha hl hp hν
  have := sample_prob h
  have := sample_prob hH
  have := tape_prob
  let L := fun w : ℝ × Sample × Sample × Tape => (w.1,w.2.1)
  let R := fun w : ℝ × Sample × Sample × Tape =>
    ((w.1,w.2.2.1),shuffle G w.2.2.1 w.2.2.2)
  have ml : MeasurePreserving L (uniform.prod ρ) (uniform.prod H.sample) :=
    (MeasurePreserving.id uniform).prod hm
  have mr : MeasurePreserving R (uniform.prod ρ) ((uniform.prod G.sample).prod tape) :=
    ((measurePreserving_prodAssoc uniform G.sample tape).symm _).comp
      ((MeasurePreserving.id uniform).prod hn)
  let F := fun z => H.score (H.play r z) + (G.J-H.J)*elapsed (H.play r z)
  let U := fun z : (ℝ × Sample) × Tape => G.score (G.play (thin p z.2 r) z.1)
  have hmF : Measurable F := (H.measurable_score.comp hr.1).add
    (measurable_const.mul (Clip.elapsed_meas hr))
  have hmU : Measurable U := G.measurable_score.comp (measurable_play_thin p ha.symm hr)
  have hi := integrable_score hH hr
  have hj := (Clip.elapsed_int hH hr).const_mul (G.J-H.J)
  have hiF : Integrable F (uniform.prod H.sample) := hi.add hj
  have heq : F ∘ L =ᵐ[uniform.prod ρ] U ∘ R := by
    filter_upwards [(measurePreserving_snd (μ := uniform)).quasiMeasurePreserving.ae he] with w hw
    change H.score (H.play r (w.1,w.2.1)) + (G.J-H.J)*elapsed (H.play r (w.1,w.2.1)) =
      G.score (G.play (thin p (shuffle G w.2.2.1 w.2.2.2) r) (w.1,w.2.2.1))
    rw [play_thin]
    simp only [play,hw,score,hb]
    ring
  have hiU : Integrable U ((uniform.prod G.sample).prod tape) :=
    (mr.integrable_comp hmU.aestronglyMeasurable).mp
      ((ml.integrable_comp_of_integrable hiF).congr heq)
  calc
    _ = ∫ z, F z ∂uniform.prod H.sample := by
      unfold F
      rw [integral_add hi hj,integral_const_mul]
      rfl
    _ = ∫ z, U z ∂(uniform.prod G.sample).prod tape := by
      rw [← integral_pull ml hmF,← integral_pull mr hmU]
      exact integral_congr_ae heq
    _ ≤ ∫ _ : Tape, G.V ∂tape := by
      rw [integral_prod_symm U hiU]
      exact integral_mono hiU.integral_prod_right (integrable_const _) fun q =>
        value_le_V h (legal_thin p q ha.symm hr)
    _ = G.V := by rw [integral_const,probReal_univ,one_smul]

theorem dilation (h : G.bounded B) (S : Set ℕ) (hs : s ∈ Ioc 0 1) (ht : t ∈ Ioc s 1)
    (hr : (G.subset S s).Legal r) :
    let F := G.subset S s
    F.value r + (t-s)*G.J*(∫ z, elapsed (F.play r z) ∂uniform.prod F.sample) ≤ G.v S t := by
  have ht0 := hs.1.trans ht.1
  have hp : s/t ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos hs.1 ht0).le,(div_le_one ht0).mpr ht.1.le⟩
  have hν : (G.subset S s).ν = ENNReal.ofReal (s/t) • (G.subset S t).ν := by
    simp only [Game.subset,smul_smul,← ENNReal.ofReal_mul hp.1,div_mul_cancel₀ _ ht0.ne']
  dsimp only
  rw [sub_mul]
  exact compare (bounded_subset h S ⟨ht0.le,ht.2⟩) (bounded_subset h S ⟨hs.1.le,hs.2⟩)
    rfl rfl hp hν rfl hr

end Sharp.PS.Thin
