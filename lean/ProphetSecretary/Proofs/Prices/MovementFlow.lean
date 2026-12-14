module

public import ProphetSecretary.Prices
public import ProphetSecretary.Proofs.Games.PoolOne
public import ProphetSecretary.Proofs.Games.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The shorter-horizon simulation from ran.tex:563–583, expressed
through the finite first-arrival equations. The infinitesimal cost
of shortening time and independently deleting each pending label
is t v'(t) + ∑ⱼ (v(t)-v₋ⱼ(t)). We prove that it is at most v(t).
The first-arrival equation rewrites that cost as the running reward
plus the sum of the gains at the respective rejection prices. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace Sharp.Prices.Movement
open PS PS.Flow Game

variable {G : Game} {i : ℕ} {S : Finset ℕ} {B t s : ℝ}

theorem compare_until {D d : ℝ → ℝ} {n : ℕ} (ht : t ∈ Ioc (0:ℝ) 1)
    (hc : ContinuousOn D (Icc 0 1)) (h0 : n = 0 → D 0 ≤ 0)
    (hd : ∀ s ∈ Ioo (0:ℝ) t, HasDerivAt D (d s) s)
    (hle : ∀ s ∈ Ioo (0:ℝ) t, s*d s ≤ -(n:ℝ)*D s) : D t ≤ 0 := by
  let f (u : ℝ) := t*u
  have hf : Continuous f := by unfold f; fun_prop
  have hm : MapsTo f (Icc 0 1) (Icc 0 1) := fun _ hu =>
    ⟨mul_nonneg ht.1.le hu.1, (mul_le_of_le_one_right ht.1.le hu.2).trans ht.2⟩
  have hi : MapsTo f (Ioo 0 1) (Ioo 0 t) := fun _ hu =>
    ⟨mul_pos ht.1 hu.1,mul_lt_of_lt_one_right ht.1 hu.2⟩
  have he : f 1 = t := mul_one t
  suffices hh : (D ∘ f) 1 ≤ 0 by simpa [he] using hh
  refine Pool.compare (d := fun u => d (f u)*t) (n := n) (hc.comp hf.continuousOn hm) ?_ ?_ ?_
    (right_mem_Ioc.mpr zero_lt_one)
  · simpa [f] using h0
  · intro u hu
    exact (hd _ (hi hu)).comp u (show HasDerivAt f t u from by
      simpa using (hasDerivAt_id' u).const_mul t)
  · intro u hu _
    have hh := hle _ (hi hu)
    rw [Function.comp_apply,← mul_div_assoc,← neg_div,le_div_iff₀ hu.1]
    unfold f at *
    linarith only [hh]

theorem gain_anti {μ : Law} (ho : Offer μ) : Antitone (gain μ) := by
  have := ho.1
  have hp (v : ℝ) : Integrable (fun x => pos (x-v)) μ :=
    (ho.2.2.sub (integrable_const v)).sup (integrable_const (0:ℝ))
  exact fun _ _ hab => integral_mono (hp _) (hp _)
    (fun x => max_le_max (sub_le_sub_left hab x) le_rfl)

theorem erase_sub (hS : (S : Set ℕ) ⊆ G.active) (i : ℕ) :
    ((S.erase i : Finset ℕ) : Set ℕ) ⊆ G.active :=
  fun _ hj => hS (Finset.mem_of_mem_erase hj)

theorem insert_sub (hi : i ∈ G.active) (hS : (S : Set ℕ) ⊆ G.active) :
    ((insert i S : Finset ℕ) : Set ℕ) ⊆ G.active := by
  rw [Finset.coe_insert]
  exact insert_subset hi hS

theorem sub_value (h : regular G B) (hS : (S : Set ℕ) ⊆ G.active)
    (ht : t ∈ Ioc (0:ℝ) 1) (hs : s ∈ Ioc (0:ℝ) t) {R : Finset ℕ} (hr : R ⊆ S) :
    continuation G R s ≤ continuation G S t := by
  have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1,hs.2.trans ht.2⟩
  exact (v_mono h.1 (Ioc_subset_Icc_self hs') (Finset.coe_subset.mpr hr)).trans
    ((Time.strict h.1 h.2.2.1 h.2.1 S hS).monotoneOn hs' ht hs.2)

theorem current_nonneg (h : regular G B) (S : Finset ℕ) (ht : t ∈ Ioc (0:ℝ) 1) :
    0 ≤ continuation G S t := by
  have hr := regular_subset h S ht
  have hw := wait_le_V hr.1
  rw [hr.2.1,add_zero] at hw
  exact hr.2.2.1.le.trans hw

def benefit (G : Game) (S : Finset ℕ) (t : ℝ) (i : ℕ) :=
  gain (G.law i) (continuation G (S.erase i) t)

theorem income_eq (hν : G.ν = 0) (hj : G.J = 1) (S : Finset ℕ) (ht : 0 < t) :
    t*income G S t = t + (∑ j ∈ S, benefit G S t j) +
      (∑ j ∈ S, continuation G (S.erase j) t) - S.card*continuation G S t := by
  unfold income benefit
  rw [hj,hν,show gain 0 (continuation G S t) = 0 by simp [gain],add_zero,mul_add,mul_one,
    ← Finset.sum_div,mul_div_cancel₀ _ ht.ne',Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

theorem thinning (h : regular G B) (hν : G.ν = 0) (hj : G.J = 1)
    (hS : (S : Set ℕ) ⊆ G.active) (ht : t ∈ Ioc (0:ℝ) 1) :
    t + (∑ i ∈ S, benefit G S t i) ≤ continuation G S t := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    let L := ∑ i ∈ S, benefit G S t i
    let D (s : ℝ) := s+L-continuation G S s
    have hc : ContinuousOn D (Icc 0 1) :=
      (continuousOn_id.add continuousOn_const).sub (Cut.continuous_v h.1 h.2.1 S)
    apply sub_nonpos.mp
    refine compare_until (D := D) (d := fun s => 1-income G S s) (n := S.card) ht hc ?_ ?_ ?_
    · intro hn
      have hw := wait_le_V (bounded_subset h.1 S (left_mem_Icc.mpr zero_le_one))
      change 0*G.J + G.bonus ≤ continuation G S 0 at hw
      rw [h.2.1,zero_mul,add_zero] at hw
      have hz : L = 0 := by simp [L, Finset.card_eq_zero.mp hn]
      simpa [D,hz] using hw
    · intro s hs
      have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1,hs.2.trans_le ht.2⟩
      exact ((hasDerivAt_id' s).add_const L).fun_sub
        (hasDerivAt_income h hS (first_equation _ _ h _ hS) hs')
    · intro s hs
      have hs' : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1,hs.2.le.trans ht.2⟩
      have hm (i : ℕ) (hi : i ∈ S) :
          s + L ≤ continuation G (S.erase i) s + benefit G S s i := by
        have hsub := erase_sub hS i
        have hh := ih _ (Finset.erase_ssubset hi) hsub hs'
        have hb : (∑ j ∈ S.erase i, benefit G S t j) ≤
            ∑ j ∈ S.erase i, benefit G (S.erase i) s j := by
          refine Finset.sum_le_sum fun j hj' => ?_
          have hj₀ := hS (Finset.mem_of_mem_erase hj')
          exact gain_anti (h.1.2.2.1 j hj₀).1 (sub_value h (erase_sub hS j) ht
            (Ioo_subset_Ioc_self hs) (Finset.erase_subset_erase j (Finset.erase_subset i S)))
        have hi' : benefit G S t i ≤ benefit G S s i :=
          gain_anti (h.1.2.2.1 i (hS hi)).1
            (sub_value h hsub ht (Ioo_subset_Ioc_self hs) le_rfl)
        unfold L
        rw [← Finset.sum_erase_add _ _ hi]
        linarith only [hh,hb,hi']
      have hsum := Finset.sum_le_sum hm
      rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at hsum
      rw [mul_sub,income_eq hν hj S hs.1]
      unfold D
      linarith only [hsum]

end Sharp.Prices.Movement
