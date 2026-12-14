module

public import ProphetSecretary.Proofs.IID.BellmanIntegral
import Mathlib.Tactic.Linarith

/-! First average over the stream, then the anchor and policy seed.
The candidate rule takes every stream gain above continuation, giving
equality in the same bound that applies to all legal policies. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.IID.Ranked
open Game

variable {I : Ranked} {s t u : ℝ} {v w : ℝ → ℝ} {q : Bool} {r : Policy}

private theorem integral_cmp {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {P : Prop} (hf : Integrable f μ) (hg : Integrable g μ)
    (he : ∀ᵐ z ∂μ, f z ≤ g z ∧ (P → f z = g z)) :
    (∫ z, f z ∂μ) ≤ ∫ z, g z ∂μ ∧ (P → (∫ z, f z ∂μ) = ∫ z, g z ∂μ) :=
  ⟨integral_mono_ae hf hg (he.mono fun _ hz => hz.1),
    fun hp => integral_congr_ae (he.mono fun _ hz => hz.2 hp)⟩

private theorem fixed_clock (h : I.equations v w) (hs : s ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (hm : Measurable (fun b => stop r u (I.scene q t b)))
    (hi : Integrable (fun b => amount (stop r u (I.scene q t b))) (batchLaw (I.μ s)))
    (hj : Integrable (I.reserve v w s q r u t) (batchLaw (I.μ s))) :
    let A := ∫ b, amount (stop r u (I.scene q t b)) ∂batchLaw (I.μ s)
    let R := ∫ b, I.reserve v w s q r u t b ∂batchLaw (I.μ s)
    A ≤ R ∧ (r = I.rule v w s q → A = R) := by
  have hc := quote_meas h hs q t
  have hn := quote_nn h hs q t
  have hgain := gain_integrable (s := s) ht hm hc hn
  have hcost := cost_int h hs ht hm
  have hbal := integral_cmp (P := r = I.rule v w s q) (hi.add hcost) (hj.add hgain)
    ((sound_ae I s t).mono (fun b hb => path_bound h hs ht hb (r := r) (u := u) (q := q) rfl))
  simp only [Pi.add_def,integral_add hi hcost,integral_add hj hgain] at hbal
  have hp := stream_bound (s := s) ht hm hc hn
  dsimp only
  unfold cost at hbal
  constructor
  · linarith only [hbal.1,hp]
  intro hr
  have he := stream_equal (s := s) ht hm hc hn (hr ▸ rule_stream I v w hs q t u)
  linarith only [hbal.2 hr,he]

private theorem fixed_seed (h : I.equations v w) (hs : s ∈ Ioc (0:ℝ) 1)
    (hr : (I.phase q s).Legal r)
    (hi : Integrable (fun z : ℝ × Batch => amount (stop r u (I.scene q z.1 z.2)))
      (uniform.prod (batchLaw (I.μ s)))) :
    let A := ∫ z : ℝ × Batch, amount (stop r u (I.scene q z.1 z.2))
      ∂uniform.prod (batchLaw (I.μ s))
    A ≤ I.target v w s q ∧ (r = I.rule v w s q → A = I.target v w s q) := by
  have hj := reserve_int h hs hr u
  have hu : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
    rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  dsimp only
  rw [integral_prod _ hi,← reserve_mean h hs hr u]
  refine integral_cmp hi.integral_prod_left hj.integral_prod_left ?_
  filter_upwards [hu,hi.prod_right_ae,hj.prod_right_ae] with t ht h1 h2
  have hm : Measurable (fun b => stop r u (I.scene q t b)) :=
    (I.phase_meas q s hr).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact fixed_clock h hs ht hm h1 h2

theorem verify (h : I.equations v w) (hs : s ∈ Ioc (0:ℝ) 1)
    (hr : (I.phase q s).Legal r) :
    (I.phase q s).value r ≤ I.target v w s q ∧
      (r = I.rule v w s q → (I.phase q s).value r = I.target v w s q) := by
  have hi := payment_int hr
  have hc := integral_cmp (P := r = I.rule v w s q) hi.integral_prod_left
    (integrable_const (I.target v w s q)) (hi.prod_right_ae.mono fun _ hx => fixed_seed h hs hr hx)
  rw [I.phase_value q s hr,integral_prod _ hi]
  simpa only [integral_const,probReal_univ,one_smul] using hc

end Sharp.IID.Ranked
