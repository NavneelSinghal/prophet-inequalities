module

public import ProphetSecretary.Proofs.IID.FinitePoissonBarrier
public import ProphetSecretary.Proofs.IID.FinitePoissonPolynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal

namespace Sharp.IID.FinitePoisson
open Sharp.IID.Finite
open scoped Ranked

variable {n : ℕ} {d s p : ℝ} {μ : Law} {I : Ranked}

def gain (I : Ranked) (x : ℝ) := ∫ v, pos (I.x v - x) ∂I.ranks

theorem gain_nonneg (I : Ranked) (x : ℝ) : 0 ≤ gain I x :=
  integral_nonneg (fun _ => le_max_right _ _)

private theorem nn {X f : ℝ → ℝ} (h0 : X 0 = 0)
    (hd : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt X (f s) (Icc 0 1) s)
    (hf : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ f s) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ X s := by
  have H (s : ℝ) (hs : s ∈ interior (Icc (0:ℝ) 1)) : HasDerivAt X (f s) s :=
    (hd s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)
  have hc : ContinuousOn X (Icc (0:ℝ) 1) := fun s hs => (hd s hs).continuousWithinAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    (fun s hs => (H s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hf s (interior_subset hs)).trans_eq (H s hs).deriv.symm)
  exact h0.ge.trans (hm (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hs) hs.1.le)

/-- Compare the contribution from any ordinary arrival, after averaging out
the number of remaining labels. The n − 1 other labels each have mass
s + (1-s)p of still being unseen or having already been rejected. -/
theorem gain_bound (hn : 2 ≤ n) (ho : OneStep n μ I)
    (hs : s ∈ Ioo (0:ℝ) 1) (hp : p ∈ Icc (w n I.rate) 1)
    {c : ℝ} (hc : 0 ≤ c) {Y : ℕ → ℝ} (hy : ∀ k, 0 ≤ Y k) :
    ∃ b ∈ Icc 0 I.rate, surv n s ((1-s)*p)*(gain I c + b*c) ≤
      (n:ℝ)*B (fun k => step μ (Y k) - w n b*Y k) s ((1-s)*p) (n-1) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp' := (w_pos n I.rate).trans_le hp.1
  obtain ⟨b,hb,h⟩ := ho c
  refine ⟨b,hb,?_⟩
  have hh (k : ℕ) : (gain I c + b*c)/(n:ℝ) ≤ step μ (Y k) - w n b*Y k :=
    (div_le_iff₀' hn').mpr (h _ (hy k))
  have hv := B_mono (n-1) hs.1.le (mul_pos (sub_pos.mpr hs.2) hp').le hh
  rw [B_const] at hv
  refine le_trans (mul_le_mul_of_nonneg_right
    (surv_le hn (Ioo_subset_Icc_self hs) hs.2 hp')
    (add_nonneg (gain_nonneg I c) (mul_nonneg hb.1 hc))) ?_
  rw [← div_le_iff₀' hn', mul_div_assoc]
  exact hv

/-- After the deterministic offer is gone, the ordinary-arrival comparison
alone suffices. -/
theorem ordinary_bound (hn : 2 ≤ n) (he : I.equations I.V I.W) (ho : OneStep n μ I)
    (hs : s ∈ Ico (0:ℝ) 1) (hp : p ∈ Icc (w n I.rate) 1) :
    surv n s ((1-s)*p)*I.V s ≤ B (V μ) s ((1-s)*p) n := by
  have hv (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt I.V (gain I (I.V s)) (Icc 0 1) s := (he.2.2 s hs).1
  have hnn := nn he.1 hv (fun s _ => gain_nonneg I (I.V s))
  refine barrier (F := fun u z => B (V μ) u z n)
    hn (continuous_B _ _) ?_ he.1 hv hnn ?_ hs hp
  · intro p _
    simp [B_zero,V]
  · intro s hs p hp
    have hu (k : ℕ) : 0 ≤ V μ k := by
      induction k with
      | zero => exact le_rfl
      | succ _ ih => exact step_nonneg μ ih
    obtain ⟨b,hb,h⟩ := gain_bound hn ho hs hp (hnn s hs) hu
    cases n with
    | zero => omega
    | succ k =>
      refine ⟨b,hb,_,?_, B_deriv k (V μ) s ((1-s)*p) (w (k+1) b)⟩
      simp only [Nat.cast_succ,Nat.add_sub_cancel] at h
      rw [neg_mul,neg_mul]
      exact neg_le_neg h


/-- The extra ordinary label competing with the constant has survival
probability at least w(n, rate), exactly the factor used to scale d. -/
theorem constant_bound (hn : 2 ≤ n) (hd : 0 ≤ d)
    (he : I.equations I.V I.W) (ho : OneStep n μ I) (hd' : I.d = w n I.rate*d)
    (hs : s ∈ Ioo (0:ℝ) 1) (hp : p ∈ Icc (w n I.rate) 1) :
    surv n s ((1-s)*p)*max I.d (I.V s) ≤
      B (fun k => max d (V μ k)) s ((1-s)*p) n := by
  have hp' := (w_pos n I.rate).trans_le hp.1
  have hz := (mul_pos (sub_pos.mpr hs.2) hp').le
  rw [mul_max_of_nonneg _ _ (show 0 ≤ surv n s ((1-s)*p) from (exp_pos _).le)]
  refine max_le ?_ ((ordinary_bound hn he ho ⟨hs.1.le,hs.2⟩ hp).trans
    (B_mono n hs.1.le hz (fun _ => le_max_right _ _)))
  refine le_trans ?_ (B_mono n hs.1.le hz (fun k => le_max_left d (V μ k)))
  rw [B_const, hd', ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hd
  have h : w n I.rate ≤ s+(1-s)*p :=
    hp.1.trans (by nlinarith [mul_le_mul_of_nonneg_left hp.2 hs.1.le])
  have hx := mul_le_mul (surv_le hn (Ioo_subset_Icc_self hs) hs.2 hp') h
    (w_pos _ _).le (pow_nonneg (add_nonneg hs.1.le hz) _)
  rwa [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)] at hx

def pendingGain (I : Ranked) (s : ℝ) :=
  (∫ z, pos (s*I.x z-I.W s) ∂I.ranks) + max I.d (I.V s)

theorem pendingGain_eq (I : Ranked) (hs : 0 ≤ s) :
    pendingGain I s = s*gain I (I.U s) + max I.d (I.V s) := by
  rw [pendingGain,gain,← integral_const_mul]
  simp only [Ranked.W, pos, ← mul_sub, mul_max_of_nonneg _ _ hs, mul_zero]

theorem pending_bound (hn : 2 ≤ n) (hd : 0 ≤ d)
    (he : I.equations I.V I.W) (ho : OneStep n μ I) (hd' : I.d = w n I.rate*d)
    (hs : s ∈ Ico (0:ℝ) 1) (hp : p ∈ Icc (w n I.rate) 1) :
    surv n s ((1-s)*p)*I.W s ≤ s*B (U μ d) s ((1-s)*p) n := by
  have hw (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt I.W (pendingGain I s) (Icc 0 1) s := (he.2.2 s hs).2
  have hnn := nn he.2.1 hw (fun s hs => by
    rw [pendingGain_eq I hs.1]
    exact add_nonneg (mul_nonneg hs.1 (gain_nonneg I _)) (le_max_of_le_left I.hd))
  refine barrier (F := fun u z => u*B (U μ d) u z n)
    hn (continuous_fst.mul (continuous_B _ _)) (fun _ _ => by simp) he.2.1 hw hnn ?_ hs hp
  intro s hs p hp
  have hu : 0 ≤ I.U s := nonneg_of_mul_nonneg_right (hnn s hs) hs.1
  obtain ⟨b,hb,h⟩ := gain_bound hn ho hs hp hu (fun k => U_nonneg k hd μ)
  have hc := constant_bound hn hd he ho hd' hs hp
  cases n with
  | zero => omega
  | succ k =>
    refine ⟨b,hb,_,?_, pending_deriv k hd μ s ((1-s)*p) (w (k+1) b)⟩
    simp only [Nat.cast_succ,Nat.add_sub_cancel] at h
    rw [pendingGain_eq I hs.1.le,Ranked.W]
    linarith only [mul_le_mul_of_nonneg_left h hs.1.le,hc]

theorem online_bound (hn : 2 ≤ n) (hd : 0 ≤ d)
    (he : I.equations I.V I.W) (hv : I.game.V = I.U 1)
    (ho : OneStep n μ I) (hd' : I.d = w n I.rate*d) : I.game.V ≤ U μ d n := by
  have hr : 1 ∈ Icc (w n I.rate) 1 :=
    ⟨(w_mem hn (right_mem_Icc.mpr I.hr.le)).2,le_rfl⟩
  have hw : ContinuousWithinAt I.W (Icc 0 1) 1 :=
    (he.2.2 _ (right_mem_Icc.mpr zero_le_one)).2.continuousWithinAt
  have hf : Continuous (fun s : ℝ => s*B (U μ d) s ((1-s)*1) n) :=
    continuous_id'.mul ((continuous_B n (U μ d)).comp (show Continuous
      (fun s : ℝ => (s,(1-s)*1)) by fun_prop))
  have hh : I.W 1 ≤ 1*B (U μ d) 1 ((1-1)*1) n := by
    have hm : Icc (0:ℝ) 1 ∈ 𝓝[<] (1:ℝ) :=
      mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self
    refine le_of_tendsto_of_tendsto (hw.tendsto.mono_left (show 𝓝[<] (1:ℝ) ≤ 𝓝[Icc 0 1] 1 from
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hm))) (hf.tendsto 1 |>.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from zero_lt_one)] with s hs
    have h := pending_bound hn hd he ho hd' ⟨hs.1.le,hs.2⟩ hr
    simpa only [surv_eq n hs.2,log_one,mul_zero,exp_zero,one_mul] using h
  rw [hv]
  simpa only [Ranked.W, sub_self, zero_mul, one_mul, B_one] using hh

end Sharp.IID.FinitePoisson
