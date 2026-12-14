module

public import ProphetSecretary.Proofs.Windows.StripNatCap
public import ProphetSecretary.Proofs.Windows.StripNatForced
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.NatControl
open Strip

theorem forced {k : ℕ} (p : Input) (r : Row) (hk : k*10^9 ≤ 4000*r.lo) :
    ∀ i < k, ∀ j, (p.full r).permit true i j → j = (p.full r).n := by
  intro i hi j hj
  have hn : (↑(i+1:ℕ):ℝ)*10^9 ≤ 4000*(r.lo:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right _ (show i+1 ≤ k from hi)).trans hk
  have h : (p.full r).t (i+1) ≤ (p.full r).q₀ := by
    change (↑(i+1:ℕ):ℝ)/↑(4000:ℕ) ≤ val r.lo
    norm_num [val] at hn ⊢
    linarith
  have ht := hj.2
  simp only at ht
  exact ht.1 h

theorem suffixControl {p : Input} {r : Row} {ks : ℕ} {bound cost : ℤ}
    {first : Band} {bs : List Band}
    (hr : Suffix ks first 4000 none bs)
    (hw : Weights (p.full r) 4000 bs)
    (hg : ∀ b ∈ bs, b.gridOK b.n = true)
    (hc : caps r true 4000 bs = true)
    (hf : Fees (p.full r) true bs)
    (hbase : (p.full r).earlier ks = Integer.weight first.l)
    (hks : ks*10^9 ≤ 4000*r.lo)
    (hp : accumulated (p.full r) true ks ≤ Integer.price cost)
    (hi : Suffix.initialOK first cost bound = true) :
    Controls (p.full r) true ((bound : ℝ)/10^9) :=
  Suffix.controls rfl rfl hr hw hg (prices_of_fees hc hf) hbase (forced p r hks) hp hi

end Sharp.Windows.StripDP.NatControl
