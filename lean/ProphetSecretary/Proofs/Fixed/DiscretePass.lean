module

public import ProphetSecretary.Proofs.Fixed.DiscreteBase
public import ProphetSecretary.Proofs.Games.Attainment
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed.Discrete
open Game PS Prices
variable {E : Normal} {x : ℝ} {i n : ℕ}

def loss (E : Normal) (i : E.ordinary.active) := E.pᵢ i * E.kᵢ i

theorem partial_sum (h : E.valid) (s : Finset E.ordinary.active) :
    ∀ᶠ n in atTop, ∑ i ∈ s, loss E i ≤ ∑' i, loss (row E n) i := by
  filter_upwards [eventually_ge_atTop (s.sup fun i => i.val),eventually_ge_atTop 1] with n hn hn'
  let H := row E n
  let T := H.ordinary.active
  have ht : T.Finite := (row_finite E n).subset fun _ hi => hi.1
  let := ht.fintype
  let r := s.filter (fun i : E.ordinary.active => 0 < E.pᵢ i)
  have he : ∑ i ∈ r, loss E i = ∑ i ∈ s, loss E i :=
    Finset.sum_filter_of_ne fun i _ hi => lt_of_le_of_ne (p_nonneg E i)
      (fun he => hi (mul_eq_zero.mpr (.inl he.symm)))
  have hp (i : r) : E.pᵢ i.val = H.pᵢ (n+i.val.val+1) := by
    have hu : i.val.val ≠ 0 := fun hh => i.val.property.2 (congrArg Nat.succ hh)
    simp [H,Normal.pᵢ,approx,Game.slots,show ¬ n+i.val.val < n by omega,
      Function.update_of_ne hu,Normal.ordinary,Game.without]
  let e (i : r) : T := by
    refine ⟨n+i.val.val+1,Or.inr ⟨n+i.val.val,?_,rfl⟩,by omega⟩
    refine ⟨Or.inr ⟨i.val.val,Or.inr ⟨i.val.property,?_⟩,rfl⟩,?_⟩
    · exact (Finset.le_sup (f:=fun i : E.ordinary.active => i.val)
        (Finset.mem_filter.mp i.property).1).trans hn
    · exact ((Finset.mem_filter.mp i.property).2.trans_eq (hp i))
  have hi : Function.Injective e := by
    intro i j he
    have hh : n+i.val.val+1 = n+j.val.val+1 := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext (by omega))
  have hl (j : T) : 0 ≤ loss H j := by
    have hq := (labels h hn' j j.property).1
    exact mul_nonneg hq.1.le (neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr hq.2).le
      (sub_le_self _ hq.1.le)))
  rw [← he, ← Finset.sum_attach]
  exact (Summable.tsum_le_tsum_of_inj e hi (fun j _ => hl j)
    (fun i => show loss E i.val ≤ loss H (e i) by
      unfold loss Normal.kᵢ
      rw [hp i]) (hasSum_fintype _).summable (hasSum_fintype _).summable).trans'
      (le_of_eq (tsum_fintype _).symm)

theorem passage (h : E.valid)
    (hf : ∀ᶠ n in atTop, C * (row E n).G.P + 0.000001 * (∑' i, loss (row E n) i) ≤
      (row E n).G.V) :
    C * E.G.P + 0.000001 * (∑' i, loss E i) ≤ E.G.V := by
  have hs : Summable (loss E) := pk_summable E h
  refine le_of_tendsto ((hs.hasSum.const_mul (0.000001:ℝ)).const_add (C*E.G.P)) ?_
  filter_upwards with s
  apply Window.online h
  filter_upwards [partial_sum h s,hf,eventually_ge_atTop 1] with n hp hn hn'
  obtain ⟨hv,he,_⟩ := row_value h hn'
  rw [he,Window.prophet h hn'] at hn
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by norm_num))).trans (hn.trans hv)


end Sharp.Fixed.Discrete
