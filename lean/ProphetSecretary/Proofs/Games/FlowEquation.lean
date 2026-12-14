module

public import ProphetSecretary.Proofs.Games.FlowNet
public import ProphetSecretary.Proofs.Games.FlowIntegral

/-! Scale the conditional first-offer calculation to a horizon s. The
density of a first label has one fewer survival factor than the density
of a first stream observation. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Flow
open Game Next
variable {G : Game} {B s : ℝ} {S T : Finset ℕ}

def integrand (G : Game) (T : Finset ℕ) (s : ℝ) (z : ℝ × ℝ) :=
  ((1-z.1)^T.card * exp (-(G.ν.real univ)*s*z.1)) *
    (max z.2 (continuation G T (s*(1-z.1))) - G.J*(s*(1-z.1)))

theorem integrated (h : regular G B) (hT : (T : Set ℕ) ⊆ G.active) (hs : s ∈ Ioc 0 1)
    (μ : Law) [IsFiniteMeasure μ] (hi : Integrable id μ) :
    ENNReal.ofReal (∫ t in (0:ℝ)..s, contribution G T μ t) =
      ENNReal.ofReal (phase G s * s^(T.card+1)) *
        ∫⁻ z, ENNReal.ofReal (integrand G T s z) ∂uniform.prod μ := by
  have hm : Integrable (integrand G T s) (uniform.prod μ) :=
    integrable_contribution_prod h hT hs μ hi
  have hp : ∀ᵐ z ∂uniform.prod μ, 0 ≤ integrand G T s z :=
    contribution_prod_nonneg h hT hs μ
  have hs' := hs.1
  rw [integral_contribution h hT hs μ hi,
    ENNReal.ofReal_mul (by unfold phase; positivity),
    ← ofReal_integral_eq_lintegral_ofReal hm hp,integral_prod _ hm]
  rfl

theorem regular_subset (h : regular G B) (S : Finset ℕ) (hs : s ∈ Ioc 0 1) :
    regular (G.subset S s) B :=
  ⟨bounded_subset h.1 _ ⟨hs.1.le,hs.2⟩,h.2.1,mul_pos hs.1 h.2.2.1,
     h.2.2.2.smul ENNReal.ofReal_lt_top⟩

theorem active_subset (hS : (S : Set ℕ) ⊆ G.active) (s : ℝ) :
    (G.subset S s).active = (S : Set ℕ) := inter_eq_right.mpr hS

theorem part (h : regular G B) (hS : (S : Set ℕ) ⊆ G.active) (hs : s ∈ Ioc 0 1)
    {j : ℕ} (hj : j ∈ (G.subset S s).indices)
    (hT : ((G.subset S s).without j).active = (T : Set ℕ))
    (_hμ : IsFiniteMeasure ((G.subset S s).marks j))
    (hx : ∀ᵐ x ∂(G.subset S s).marks j, 0 ≤ x) :
    earliestPart (G.subset S s) (net (G.subset S s)) j =
      ∫⁻ z, ENNReal.ofReal (integrand G T s z) ∂uniform.prod ((G.subset S s).marks j) := by
  let F := G.subset S s
  have hr : regular F B := regular_subset h S hs
  have ha : F.active.Finite := (active_subset hS s).symm ▸ S.finite_toSet
  have ht : ∀ᵐ t ∂uniform, t ∈ Ioo (0:ℝ) 1 := by
    rw [uniform,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hτ : (T : Set ℕ) ⊆ G.active := fun i hi => by
    rw [← hT] at hi
    exact hi.1.1
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_snd.ae hx] with z ht' hx'
  have hu : rest F (point j z) = G.subset T (s*(1-z.1)) := by
    have hu : 0 ≤ 1-z.1 := sub_nonneg.mpr ht'.2.le
    have hw : (F.without j).active = (T : Set ℕ) := hT
    change (F.without j).subset univ (1-z.1) = _
    simp only [Game.subset,inter_univ,hw,inter_eq_right.mpr hτ,ENNReal.ofReal_mul hs.1.le]
    simp only [F,without,Game.subset,smul_smul]
    rw [mul_comm (ENNReal.ofReal (1-z.1)),← mul_assoc,mul_comm (1-z.1)]
  have he : F.ν.real univ = s*G.ν.real univ := by
    simp [F,Game.subset,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.1.le]
  have hc : (F.without j).active.ncard = T.card := by
    simp only [show (F.without j).active = _ from hT,Set.ncard_coe_finset]
  change onAfter (F.without (source (point j z))) (net F) (point j z) = _
  rw [density_net hr ha (e:=point j z) hj ht' hx',hu]
  simp only [point,source,amount,hc,he,integrand,continuation,v]
  have hz : z.1 < 1 := ht'.2
  have hw : F.J = s*G.J := rfl
  rw [← ENNReal.ofReal_mul (by positivity),hw,show -(s*G.ν.real univ)*z.1 =
    -(G.ν.real univ)*s*z.1 by ring]
  congr 1
  ring


theorem contribution_nonneg (h : regular G B) (hT : (T : Set ℕ) ⊆ G.active) (hs : s ∈ Ioc 0 1)
    (μ : Law) [IsFiniteMeasure μ] (hi : Integrable id μ) :
    0 ≤ ∫ t in (0:ℝ)..s, contribution G T μ t := by
  rw [integral_contribution h hT hs μ hi]
  have hs' := hs.1
  apply mul_nonneg (by unfold phase; positivity)
  have hm : Integrable (integrand G T s) (uniform.prod μ) :=
    integrable_contribution_prod h hT hs μ hi
  change 0 ≤ ∫ u, ∫ x, integrand G T s (u,x) ∂μ ∂uniform
  rw [← integral_prod _ hm]
  exact integral_nonneg_of_ae (contribution_prod_nonneg h hT hs μ)

theorem stream_integrable (h : regular G B) : Integrable id G.ν := by
  have : IsFiniteMeasure G.ν := ⟨h.2.2.2.1⟩
  apply Integrable.of_bound measurable_id.aestronglyMeasurable B
  exact h.2.2.2.2.mono fun x hx => by simpa [abs_of_pos hx.1] using hx.2

theorem part_stream (h : regular G B) (hS : (S : Set ℕ) ⊆ G.active) (hs : s ∈ Ioc 0 1) :
    let F := G.subset S s
    ENNReal.ofReal (phase G s * s^S.card) * earliestPart F (net F) 0 =
      ENNReal.ofReal (∫ t in (0:ℝ)..s, contribution G S G.ν t) := by
  intro F
  have : IsFiniteMeasure G.ν := ⟨h.2.2.2.1⟩
  have hw : (F.without 0).active = (S:Set ℕ) := by
    simpa [without] using (active_subset hS s)
  have hi : IsFiniteMeasure (F.marks 0) := ⟨(regular_subset h S hs).2.2.2.1⟩
  have hx : ∀ᵐ x ∂F.marks 0, 0 ≤ x := (regular_subset h S hs).2.2.2.2.mono fun _ hy => hy.1.le
  have hs' := hs.1
  dsimp only [F]
  rw [part h hS hs (j:=0) (mem_insert _ _) hw hi hx,integrated h hS hs G.ν (stream_integrable h)]
  change ENNReal.ofReal (phase G s * s^S.card) *
    (∫⁻ z, ENNReal.ofReal (integrand G S s z) ∂uniform.prod (ENNReal.ofReal s • G.ν)) = _
  rw [Measure.prod_smul_right,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ← ENNReal.ofReal_mul (by unfold phase; positivity),pow_succ,← mul_assoc]

theorem part_label (h : regular G B) (hS : (S : Set ℕ) ⊆ G.active) (hs : s ∈ Ioc 0 1)
    {i : ℕ} (hi : i ∈ S) :
    let F := G.subset S s
    ENNReal.ofReal (phase G s * s^S.card) * earliestPart F (net F) (i+1) =
      ENNReal.ofReal (∫ t in (0:ℝ)..s, contribution G (S.erase i) (G.law i) t) := by
  intro F
  have ho := (h.1.2.2.1 i (hS hi)).1
  have := ho.1
  have hA : F.active = (S:Set ℕ) := active_subset hS s
  have hw : (F.without (i+1)).active = (S.erase i : Set ℕ) := by
    ext k
    simp [without,hA,and_comm]
  have hj : i+1 ∈ F.indices := Or.inr ⟨_,hA.symm ▸ (show i ∈ (S:Set ℕ) from hi),rfl⟩
  have hT : (S.erase i : Set ℕ) ⊆ G.active := fun _ hk => hS (Finset.mem_of_mem_erase hk)
  have hm : IsFiniteMeasure (F.marks (i+1)) := by change IsFiniteMeasure (G.law i); infer_instance
  dsimp only [F]
  rw [part h hS hs hj hw hm ho.2.1,integrated h hT hs (G.law i) ho.2.2,
    Finset.card_erase_add_one hi]
  rfl


theorem first_equation (G : Game) (B : ℝ) (h : regular G B) (S : Finset ℕ)
    (hS : (S : Set ℕ) ⊆ G.active) (s : ℝ) (hs : s ∈ Ioc 0 1) : equation G S s := by
  let F := G.subset S s
  have hr : regular F B := regular_subset h S hs
  have hA : F.active = (S:Set ℕ) := active_subset hS s
  have ha : F.active.Finite := hA.symm ▸ S.finite_toSet
  have hlabels : ha.toFinset = S := by ext i; simp [hA]
  have hw : F.J ≤ F.V := by simpa only [hr.2.1,add_zero] using wait_le_V hr.1
  have hv : 0 ≤ continuation G S s - G.J*s := by rw [mul_comm];exact sub_nonneg.mpr hw
  have hs' := hs.1
  have hp : 0 ≤ phase G s * s^S.card := by unfold phase; positivity
  have : IsFiniteMeasure G.ν := ⟨h.2.2.2.1⟩
  have ht := contribution_nonneg h hS hs G.ν (stream_integrable h)
  have hl (i : ℕ) (hi : i ∈ S) :
      0 ≤ ∫ t in (0:ℝ)..s, contribution G (S.erase i) (G.law i) t := by
    have ho := (h.1.2.2.1 i (hS hi)).1
    have := ho.1
    exact contribution_nonneg h (fun _ hk => hS (Finset.mem_of_mem_erase hk)) hs _ ho.2.2
  unfold equation
  apply (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hp hv)
    (add_nonneg ht (Finset.sum_nonneg hl))).mp
  have hm : ENNReal.ofReal (continuation G S s - G.J*s) = mean F (net F) := by
    rw [mean_net hr,mul_comm]
    rfl
  rw [ENNReal.ofReal_mul hp,hm,split_mean hr.1 ha hr.2.2.2.1 (net_obs hr),net_empty hr,
    hlabels,ENNReal.ofReal_add ht (Finset.sum_nonneg hl),ENNReal.ofReal_sum_of_nonneg hl]
  simp only [ite_self,lintegral_zero,zero_add,mul_add,Finset.mul_sum]
  exact congrArg₂ (· + ·) (part_stream h hS hs)
    (Finset.sum_congr rfl fun i hi => part_label h hS hs hi)

end Sharp.PS.Flow
