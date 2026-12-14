module

public import ProphetSecretary.Proofs.Windows.StripEdge
public import ProphetSecretary.Proofs.Windows.StripLivePieceData
public import ProphetSecretary.Proofs.Windows.Order
public import ProphetSecretary.Proofs.Windows.BaselineReciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Initial polygon update. An upper bound for one ordered edge
telescopes over all masses. The argument works when the final mass
exhausts the budget and for labels of mass zero. -/

@[expose] public section
noncomputable section
open Real Set
open scoped Classical
namespace Sharp.Windows.Strip
open Profile Potential

variable {n : ℕ} {A : System n} {U Uc : Fn}
variable {g y b M k H c : ℝ}

theorem telescope_sum (z : Fin n → ℝ) (P : Fn)
    (s : Finset (Fin n)) (hs : ∀ i ∈ s, ∀ j, j < i → j ∈ s) :
    ∑ i ∈ s, (P (remaining z i) - P (remaining z i-z i)) =
      P 1 - P (1-∑ i ∈ s, z i) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun ha => (hlt a ha).false
    have hs' (i : Fin n) (hi : i ∈ s) (j : Fin n) (hji : j < i) : j ∈ s :=
      (Finset.mem_insert.mp (hs i (Finset.mem_insert_of_mem hi) j hji)).resolve_left
        (hji.trans (hlt i hi)).ne
    have he : Finset.univ.filter (· < a) = s := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h => (Finset.mem_insert.mp
        (hs a (Finset.mem_insert_self _ _) i h)).resolve_left h.ne,hlt i⟩
    rw [Finset.sum_insert ha,ih hs',Finset.sum_insert ha,remaining,he,
      sub_sub,add_comm (z a)]
    ring

theorem delta_le (h : Upper A U Uc) (hy : y ∈ Ioo (0:ℝ) 1) {f : Fn} (hf : ∀ r, 0 ≤ f r)
    (he : ∀ r z, 0 ≤ z → z ≤ r → r ≤ 1 →
      z*edge A.g y U Uc r z ≤ f r-f (r-z)) : A.Δ y ≤ f 1 := by
  obtain ⟨σ,hσ⟩ := Profile.order h y hy
  let z := A.mass y ∘ σ
  have hz (i : Fin n) : 0 ≤ z i := (mass_bounds h.base _ _).1
  have htotal : ∑ i, z i ≤ 1 := by
    change ∑ i, A.mass y (σ i) ≤ 1
    rw [Equiv.sum_comp]
    exact (subset_bound h.base y Finset.univ).trans (sub_le_self _
      (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (chance_unit i y).2))
  have hr (i : Fin n) : remaining z i ∈ Icc (z i) 1 := by
    have hi := (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun j => j ≤ i) Finset.univ) (fun j _ _ => hz j)).trans htotal
    rw [prefix_sum] at hi
    exact ⟨by linarith only [hi],sub_le_self _ (Finset.sum_nonneg fun j _ => hz j)⟩
  have ht := telescope_sum z f Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  exact hσ.trans ((Finset.sum_le_sum fun i _ => he _ (z i) (hz i) (hr i).1 (hr i).2).trans
    (ht.trans_le (sub_le_self _ (hf _))))

theorem update (h : Upper A U Uc) (hy : y ∈ Ioo (0:ℝ) 1) (hs : Shape y b M k H c)
    (hb : b ≤ rate A.g y U) (hm : y*M ≤ ∫ t in (0:ℝ)..y, gap A.g y U Uc t)
    (hlive : ∀ r ∈ Ioc y (1:ℝ), Safe y b k H c (gap A.g y U Uc) r)
    {d : ℝ} (hd : Potential.P y k H c 1 ≤ d) (hd1 : d ≤ 1) :
    A.F y ≤ A.g/(1-A.g*d) := by
  have hc := (h.envelope hy).cont
  have hd' : A.Δ y ≤ d := by
    apply le_trans _ hd
    refine delta_le h hy hs.nonneg ?_
    intro r z hz hzr hru
    rcases le_or_gt r y with hr|hr
    · rw [edge_zero hy.1 hz hzr hr h.base.2.2.1.1.le hc,mul_zero]
      exact sub_nonneg.mpr (hs.mono (sub_le_self _ hz))
    rcases le_or_gt y (r-z) with hq|hq
    · exact hs.secant hz hru hq (edge_jensen hy.1 hz hq hs.b_pos.le hb hs.M_pos.le
        (sub_nonneg.mp hs.c_nn) hs.M_lt.le hc hm)
    have hzero : Potential.P y k H c (r-z) = 0 := by rw [Potential.P,ite_eq_left hq]
    rw [hzero,sub_zero]
    by_contra! hbad
    obtain ⟨hx,hx',ht,hlt⟩ := edge_live hy.1.le hz hzr hs.b_pos.le hb hc (hs.nonneg r) hbad
    exact hlt.not_ge (hlive r ⟨hr,hru⟩ _ hx hx' ht)
  have hg := h.base.2.2.1
  have hp := hg.1.trans_le (F_lower h.base (Ioo_subset_Icc_self hy))
  have hdpos : 0 < 1-A.g*d := sub_pos.mpr
    ((mul_le_of_le_one_right hg.1.le hd1).trans_lt hg.2)
  have hw : (1-A.g*d)/A.g ≤ 1/A.F y := by
    rw [reciprocal h.base (Ioo_subset_Icc_self hy),sub_div,mul_div_cancel_left₀ _ hg.1.ne']
    exact sub_le_sub_left hd' _
  rw [div_le_div_iff₀ hg.1 hp,one_mul,mul_comm] at hw
  exact (le_div_iff₀ hdpos).mpr hw

end Sharp.Windows.Strip
