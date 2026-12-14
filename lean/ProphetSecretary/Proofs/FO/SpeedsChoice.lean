module

public import ProphetSecretary.Proofs.FO.SpeedsCube

/-! The fixed point and the change of weights in Lemma fp of free-order.tex. -/

@[expose] public section
noncomputable section

namespace Sharp.FO.Choice
open Set Real

variable {n : ℕ} [NeZero n]

private def normalize (v : Fin n → ℝ) (i : Fin n) := v i / ∑ j, v j

private lemma sum_pos {v : Fin n → ℝ} (h : ∀ i, 0 < v i) : 0 < ∑ j, v j :=
  Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty

private lemma normalize_pos {v : Fin n → ℝ} (h : ∀ i, 0 < v i) : Speeds (normalize v) := by
  refine ⟨fun i => div_pos (h i) (sum_pos h), ?_⟩
  simp only [normalize, ← Finset.sum_div, div_self (sum_pos h).ne']

private lemma continuous_normalize {v : (Fin n → ℝ) → Fin n → ℝ}
    (hv : ∀ i, Continuous fun x => v x i) (hp : ∀ x i, 0 < v x i) :
    Continuous (fun x => normalize (v x)) :=
  continuous_pi fun i => (hv i).div
    (continuous_finsetSum _ (fun j _ => hv j)) (fun x => (sum_pos (hp x)).ne')

/-- Extend the map to a cube by raising coordinates below the paper's
lower bound and normalizing. This leaves every possible output unchanged. -/
private lemma fixed_point (F : (Fin n → ℝ) → Fin n → ℝ)
    (hc : ∀ i, ContinuousOn (fun a => F a i) {a | Speeds a})
    {B : ℝ} (hb : ∀ a, Speeds a → ∀ i, F a i ∈ Icc 0 B)
    {k : ℝ} (hk : 0 < k) :
    ∃ a : Fin n → ℝ, Speeds a ∧ normalize (fun i => exp (k * F a i)) = a := by
  let ε := 1 / (n * exp (k * B))
  have hn : 0 < n := NeZero.pos _
  have hε : 0 < ε := by unfold ε; positivity
  let R := fun x : Fin n → ℝ => normalize (fun i => max ε (x i))
  have hp : ∀ x : Fin n → ℝ, ∀ i, 0 < max ε (x i) := fun _ _ => hε.trans_le (le_max_left ..)
  have hR : ∀ x, Speeds (R x) := fun x => normalize_pos (hp x)
  have hRc : Continuous R :=
    continuous_normalize (fun i => continuous_const.max (continuous_apply i)) hp
  let v := fun x i => exp (k * F (R x) i)
  have hv : ∀ x i, 0 < v x i := fun _ _ => exp_pos _
  have hvc : ∀ i, Continuous fun x => v x i := fun i =>
    (continuous_const.mul ((hc i).comp_continuous hRc hR)).rexp
  let G := fun x => normalize (v x)
  have hG : ∀ x, Speeds (G x) := fun x => normalize_pos (hv x)
  have hmap : MapsTo G (Icc 0 1) (Icc 0 1) := by
    intro x _
    refine ⟨fun i => ((hG x).1 i).le, fun i => ?_⟩
    exact (Finset.single_le_sum (f := G x) (fun j _ => ((hG x).1 j).le)
      (Finset.mem_univ i)).trans_eq (hG x).2
  obtain ⟨a,_,ha⟩ := Cube.fixed_point G (continuous_normalize hvc hv).continuousOn hmap
  have ha' : Speeds a := ha ▸ hG a
  have he : ∀ i, ε ≤ a i := by
    intro i
    rw [← congrFun ha i]
    refine div_le_div₀ (hv a i).le ?_ (sum_pos (hv a)) ?_
    · exact one_le_exp_iff.mpr (mul_nonneg hk.le (hb _ (hR a) i).1)
    · calc
        ∑ j, v a j ≤ ∑ _j : Fin n, exp (k * B) := Finset.sum_le_sum fun j _ =>
          exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb _ (hR a) j).2 hk.le)
        _ = _ := by simp
  have hra : R a = a := by
    funext j
    simp [R, normalize, max_eq_right (he _), ha'.2]
  refine ⟨a,ha',?_⟩
  change normalize (fun i => exp (k * F (R a) i)) = a at ha
  rwa [hra] at ha

/-- The gap bound follows directly from t ≤ exp t. This uses k = n/δ
instead of the smaller sufficient value log(n)/δ from the entropy bound. -/
private lemma gap {a L : Fin n → ℝ} (ha : Speeds a) {δ k : ℝ}
    (hδ : 0 < δ) (hk : k = n / δ) (hf : normalize (fun i => exp (k * L i)) = a) :
    sSup (range L) - (∑ i, a i * L i) ≤ δ := by
  have hk0 : 0 < k := by rw [hk]; exact div_pos (Nat.cast_pos.mpr (NeZero.pos _)) hδ
  apply sub_le_iff_le_add.mpr
  apply csSup_le (range_nonempty L)
  rintro _ ⟨j,rfl⟩
  have h : ∀ i, a i * (k * (L j - L i)) ≤ 1 := by
    intro i
    have hu : k * (L j - L i) ≤ exp (k * (L j - L i)) := by
      linarith [add_one_le_exp (k * (L j - L i))]
    refine (mul_le_mul_of_nonneg_left hu (ha.1 i).le).trans ?_
    rw [mul_sub, exp_sub, ← congrFun hf i]
    unfold normalize
    rw [div_mul_div_comm, mul_comm _ (exp (k * L i)), mul_div_mul_left _ _ (exp_pos _).ne']
    exact (div_le_one (sum_pos (fun i => exp_pos _))).mpr
      (Finset.single_le_sum (fun i _ => (exp_pos (k * L i)).le) (Finset.mem_univ j))
  have hs : ∑ i, a i * (k * (L j - L i)) ≤ (n : ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have he : k * (L j - ∑ i, a i * L i) ≤ k * δ := by
    calc
      _ = k * ((∑ i, a i) * L j - ∑ i, a i * L i) := by rw [ha.2,one_mul]
      _ = ∑ i, a i * (k * (L j - L i)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ n := hs
      _ = k * δ := by rw [hk,div_mul_cancel₀ _ hδ.ne']
  exact sub_le_iff_le_add.mp (le_of_mul_le_mul_left he hk0)

/-- The covariance identity allows ties in the speeds to have different
weights, since these ties give zero difference in load. -/
private lemma reweight {a L : Fin n → ℝ} (ha : Speeds a) {δ : ℝ}
    (hg : sSup (range L) - (∑ i, a i * L i) ≤ δ)
    (ho : ∀ i j, L i ≤ L j ↔ a i ≤ a j)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hm : ∀ i j, a i < a j → w i ≤ w j) :
    sSup (range L) - 1 ≤ δ + (∑ i, a i*w i*(L i-1))/(∑ i, a i*w i) := by
  have hp := sum_pos (fun i => mul_pos (ha.1 i) (hw i))
  have hpair : ∀ i j,
      a i * w i * (a j * L j) + a i * L i * (a j * w j) ≤
      a i * w i * L i * a j + a i * (a j * w j * L j) := by
    intro i j
    have hh : 0 ≤ (w i - w j) * (L i - L j) := by
      rcases lt_trichotomy (a i) (a j) with lt | eq | gt
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm i j lt))
          (sub_nonpos.mpr ((ho i j).mpr lt.le))
      · rw [le_antisymm ((ho i j).mpr eq.le) ((ho j i).mpr eq.ge), sub_self, mul_zero]
      · exact mul_nonneg (sub_nonneg.mpr (hm j i gt)) (sub_nonneg.mpr ((ho j i).mpr gt.le))
    linarith only [mul_nonneg (mul_pos (ha.1 i) (ha.1 j)).le hh]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hpair i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ha.2,
    mul_one, one_mul] at hs
  rw [← sub_le_iff_le_add', le_div_iff₀ hp]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  linarith only [hs,mul_le_mul_of_nonneg_right hg hp.le]

theorem speeds_of_continuous (F : (Fin n → ℝ) → Fin n → ℝ)
    (hc : ∀ i, ContinuousOn (fun a => F a i) {a | Speeds a})
    {B : ℝ} (hb : ∀ a, Speeds a → ∀ i, F a i ∈ Icc 0 B)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ a : Fin n → ℝ, Speeds a ∧
      let L := F a
      let top := sSup (range L)
      top - (∑ i, a i * L i) ≤ δ ∧
      (∀ i j, L i ≤ L j ↔ a i ≤ a j) ∧
      ∀ w : Fin n → ℝ, (∀ i, 0 < w i) → (∀ i j, a i < a j → w i ≤ w j) →
        top - 1 ≤ δ + (∑ i, a i*w i*(L i-1))/(∑ i, a i*w i) := by
  let k := (n : ℝ) / δ
  have hk : 0 < k := div_pos (Nat.cast_pos.mpr (NeZero.pos _)) hδ
  obtain ⟨a,ha,hf⟩ := fixed_point F hc hb hk
  have hgap := gap ha hδ rfl hf
  have ho : ∀ i j, F a i ≤ F a j ↔ a i ≤ a j := by
    intro i j
    conv_rhs => rw [← congrFun hf i, ← congrFun hf j]
    unfold normalize
    rw [div_le_div_iff_of_pos_right (sum_pos (fun i => exp_pos _)), exp_le_exp,
      mul_le_mul_iff_right₀ hk]
  exact ⟨a, ha, hgap, ho, reweight ha hgap ho⟩

end Sharp.FO.Choice
