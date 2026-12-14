module

public import ProphetSecretary.Proofs.Windows.StripNatPrefixCost
public import ProphetSecretary.Proofs.Windows.StripEndpointArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Before the cutoff, a forced cell has no kernel contribution. The
signed first ordinate is the negative of a lifted price. One trillionth
of price is 2^44 units of the integer control. -/

@[expose] public section
namespace Sharp.Windows.StripDP.NatControl.PrefixLine
open Strip Integer

def early (b : PrefixLine) (p : Input) (s : Endpoint.Sums) (e : ℕ) : Bool :=
  let q := -b.first / 2^44
  decide (b.s = 1 ∧ 1 ≤ e ∧ e ≤ 4000 ∧ e ≤ p.starIndex ∧ -b.first ≤ q*2^44) &&
    Endpoint.check s p (e-1) 1000 q

theorem early.sound {p : Input} {row : Row} {s : Endpoint.Sums} {e : ℕ} {b : PrefixLine}
    (mesh : (p.full row).valid) (areas : s.Valid p) (h : b.early p s e = true) :
    b.upper (p.full row) e := by
  obtain ⟨hb,hq⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hs,he,hm,hstar,hcost⟩ := of_decide_eq_true hb
  have hp := Endpoint.check_sound mesh areas (show e-1 < 4000 by omega) le_rfl hq
  have hc := (Int.cast_le (R:=ℝ)).mpr hcost
  push_cast at hc
  have ht : (p.full row).t (e-1+1) ≤ (p.full row).star := by
    rw [Nat.sub_add_cancel he]
    change (e:ℝ)/(↑(4000:ℕ):ℝ) ≤ (p.starIndex:ℝ)/4000
    rw [Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hstar) (by norm_num)
  intro i hi
  have hi0 : i = 0 := by omega
  have hn : (p.full row).n ≠ 0 := by change 1000 ≠ 0; decide
  rw [hi0,hs,Nat.add_zero,Nat.cast_zero,zero_div]
  simp only [line,sub_zero,one_mul,zero_mul,add_zero,Test.charge,ite_eq_right hn,
    true_and,ite_eq_left ht]
  change 0 - Grid.J (p.full row) ((e-1:ℕ)/(↑(4000:ℕ):ℝ))
    ((1000:ℕ)/(↑(1000:ℕ):ℝ)) ≤ price b.first
  norm_num [StripChord.S,price] at hp ⊢
  linarith only [hp,hc]

end Sharp.Windows.StripDP.NatControl.PrefixLine
