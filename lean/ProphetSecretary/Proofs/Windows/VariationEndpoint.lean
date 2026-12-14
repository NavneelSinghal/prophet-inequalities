module

public import ProphetSecretary.Proofs.Windows.VariationPhi

/-! Endpoint averages and the difference quotient of the contribution.
We use positive terminal perturbations even for a tail that vanishes at t.
In that case the coefficient of the interior term vanishes by uniqueness. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Variation
open Percentile

variable {ρ G w z : Fn} {M t c a b x y : ℝ} {u v : Cut}

variable {f : ℝ → Cut} {p : Weights} {g : ℝ}

def avg (ρ w : Fn) (f : ℝ → Cut) (t b : ℝ) :=
  (∫ x in t..b, charge ρ w (f b) x) / (b-t)

namespace FamilyState
variable (s : FamilyState ρ G f) (d : Data ρ G M) (hρ : IsTail ρ)
include s d hρ

lemma endpoint_bound {K : NNReal} (hw : LipschitzOnWith K w unit)
    (ht : t ∈ unit) (hb : b ∈ unit) (htb : t < b) :
    |avg ρ w f t b - ρ t * w ((f t).Y t)| ≤
      K * ((b-t) + (b-t)*M*C M) + (ρ t - ρ b)*|w ((f t).Y t)| := by
  let Z := ρ t * w ((f t).Y t)
  have he : avg ρ w f t b - Z =
      (∫ x in t..b, charge ρ w (f b) x - Z) / (b-t) := by
    rw [intervalIntegral.integral_sub
      (subint ((s.state b hb).charge_int d hw.continuousOn) ht.1 htb.le le_rfl)
      intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ (sub_pos.mpr htb).ne']
    rfl
  change |avg ρ w f t b - Z| ≤ _
  rw [he,abs_div,abs_of_pos (sub_pos.mpr htb),div_le_iff₀ (sub_pos.mpr htb)]
  apply abs_int htb.le
  intro x hx
  have st := s.state t ht
  have sb := s.state b hb
  have hxt : x ∈ Icc 0 b := ⟨ht.1.trans hx.1,hx.2⟩
  have htb' : t ∈ Icc 0 b := ⟨ht.1,htb.le⟩
  have htt := right_mem_Icc.mpr ht.1
  have hl := hw.dist_le_mul _ (sb.maps hxt) _ (st.maps htt)
  rw [Real.dist_eq,Real.dist_eq] at hl
  have hdist : |(f b).Y x - (f t).Y t| ≤ b-t + (b-t)*M*C M := by
    refine (abs_sub_le _ ((f b).Y t) _).trans (add_le_add ?_ ?_)
    · exact (sb.bound t htb' x hxt hx.1).trans (by rw [one_mul]; exact sub_le_sub_right hx.2 _)
    · rw [abs_sub_comm]
      exact s.Y_dist d hρ hb htb' htt
  refine (abs_sub_le _ (ρ x * w ((f t).Y t)) _).trans (add_le_add ?_ ?_)
  · rw [charge,← mul_sub,abs_mul,abs_of_nonneg (d.bounds x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (d.bounds x).2).trans
      (hl.trans (mul_le_mul_of_nonneg_left hdist K.coe_nonneg))
  · unfold Z
    rw [abs_sub_comm,← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (d.anti hx.1))]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (d.anti hx.2) _) (abs_nonneg _)

lemma endpoint {K : NNReal} (hw : LipschitzOnWith K w unit)
    (ht : t ∈ unit) (hr : ContinuousAt ρ t) {B : ℕ → ℝ}
    (hb : ∀ n, B n ∈ Ioo t 1) (hl : Tendsto B atTop (𝓝 t)) :
    Tendsto (fun n => avg ρ w f t (B n)) atTop (𝓝 (ρ t * w ((f t).Y t))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n =>
    s.endpoint_bound d hρ hw ht ⟨ht.1.trans (hb n).1.le,(hb n).2.le⟩ (hb n).1) ?_
  have h₁ := hl.sub (tendsto_const_nhds (x := t))
  have h₂ := (tendsto_const_nhds (x := ρ t)).sub (hr.tendsto.comp hl)
  have h := ((h₁.add ((h₁.mul_const M).mul_const (C M))).const_mul (K:ℝ)).add
    (h₂.mul_const |w ((f t).Y t)|)
  simp only [sub_self,zero_mul,add_zero,mul_zero] at h
  exact h

lemma interior_change (hp : p.valid g) (ht : t ∈ unit) (hb : b ∈ unit) (htb : t < b) :
    ∃ (k : ℝ) (v : Cut), 0 < k ∧ k ≤ (b-t)*M ∧ k ≤ M ∧ Pair ρ G t k (f t) v ∧
      (contribution p ρ f b - contribution p ρ f t)/(b-t) =
        avg ρ p.H f t b - avg ρ G f t b *
          (∫ x in (0:ℝ)..t, scaled ρ p.H (f t) v k x) := by
  have htb' : t ∈ Icc 0 b := ⟨ht.1,htb.le⟩
  let c := ∫ x in t..b, rate ρ G (f b).w x
  obtain ⟨hc,hm,pr⟩ := s.pair d hb htb'
  have avg_eq : avg ρ G f t b = c/(b-t) :=
    congrArg (· / (b-t)) ((s.state b hb).integral ht.1 htb.le le_rfl).symm
  obtain ⟨K,hK⟩ := H_lip hp
  have hi := (s.state b hb).charge_int d hK.continuousOn
  have hi' := subint hi le_rfl ht.1 htb.le
  have hj := (s.state t ht).charge_int d hK.continuousOn
  have split : contribution p ρ f b =
      (∫ z in (0:ℝ)..t, charge ρ p.H (f b) z) + ∫ z in t..b, charge ρ p.H (f b) z :=
    (intervalIntegral.integral_add_adjacent_intervals hi' (subint hi ht.1 htb.le le_rfl)).symm
  rcases pr.nonneg.eq_or_lt with he|hc'
  · have eq : c = 0 := he.symm
    let k := (b-t)*M
    have hk : 0 < k := mul_pos (sub_pos.mpr htb) d.pos
    obtain ⟨v,hv,_⟩ := d.exists_state ht hk.le
    refine ⟨k,v,hk,le_rfl,mul_le_of_le_one_left d.pos.le
      ((sub_le_self _ ht.1).trans hb.2),pair_of_dom (s.state t ht) (s.dom t ht) hv hk.le,?_⟩
    have H : State ρ G t 0 (f b) := eq ▸ (show State ρ G t c (f b) from pr.right)
    have hY := (s.unique d hρ ht (H.solves d)).1
    have equal : (∫ z in (0:ℝ)..t, charge ρ p.H (f b) z) = contribution p ρ f t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.1]
      intro z hz
      dsimp [charge]
      rw [hY hz]
    rw [avg_eq,eq,zero_div,zero_mul,sub_zero,split,equal,add_sub_cancel_left]
    rfl
  · have hc' : 0 < c := hc'
    refine ⟨c,f b,hc',hc,hm,pr,?_⟩
    rw [avg_eq,split]
    unfold scaled
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub hj hi']
    change ((_ + _) - (∫ z in (0:ℝ)..t, charge ρ p.H (f t) z)) / (b-t) =
      (∫ z in t..b, charge ρ p.H (f b) z)/(b-t) - _
    field_simp
    ring

end FamilyState

end Sharp.Windows.Variation
