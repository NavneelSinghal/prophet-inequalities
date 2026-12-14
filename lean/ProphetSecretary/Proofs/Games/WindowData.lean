module

public import ProphetSecretary.Proofs.Prices.ApproxMaximum
public import ProphetSecretary.Proofs.Prices.ApproxTailFail
public import ProphetSecretary.Proofs.Prices.AreaData
public import ProphetSecretary.Proofs.Finite.Clocks
public import ProphetSecretary.Proofs.Windows.Key

/-! The finite list used in win.tex:1151–1194. The ordinary approximation
occupies indices up to 2n. We place the distinguished offer immediately
after these indices, leaving all ordinary labels unchanged. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Window
open Game Prices Windows

variable {E : Normal} {n i : ℕ}

def principal (n : ℕ) := n+n+1

def full (E : Normal) (n : ℕ) : Game :=
  {approx E n with
    active := insert (principal n) (approx E n).active
    law := Function.update (approx E n).law (principal n) E.D}

theorem finite_approx (E : Normal) (n : ℕ) : (approx E n).active.Finite :=
  (finite_Iio n).union ((Approx.base_finite E n).image (fun i => n+i))

theorem fresh (E : Normal) (n : ℕ) : principal n ∉ (approx E n).active := by
  rintro (hi|⟨k,hk,he⟩)
  · change n+n+1 < n at hi
    omega
  · have hl : k ≤ n := hk.elim (fun h => h.symm ▸ Nat.zero_le _) (fun h => h.2)
    change n+k = n+n+1 at he
    omega

theorem finite (E : Normal) (n : ℕ) : (full E n).active.Finite :=
  (finite_approx E n).insert _

theorem main_law (E : Normal) (n : ℕ) : (full E n).law (principal n) = E.D :=
  Function.update_self _ _ _

theorem other_law (hi : i ∈ (approx E n).active) :
    (full E n).law i = (approx E n).law i :=
  Function.update_of_ne (show i ≠ principal n from ne_of_mem_of_not_mem hi (fresh E n)) _ _

theorem full_bound (h : E.valid) (hn : 1 ≤ n) : (full E n).bounded E.G.V := by
  have hb := Approx.approx_bound h hn
  have hl (i : ℕ) (hi : i ∈ (full E n).active) :
      Offer ((full E n).law i) ∧ ∀ᵐ x ∂(full E n).law i, x ≤ E.G.V := by
    rcases hi with rfl|hi
    · rw [main_law]
      exact h.2.2.2.1.2.2.1 0 (Area.active h)
    · rw [other_law hi]
      exact hb.2.2.1 i hi
  refine ⟨hb.1,hb.2.1,hl,hb.2.2.2.1,hb.2.2.2.2.1,fun x _ => ?_⟩
  have hf := finite E n
  rw [intensity,show (full E n).ν = 0 from rfl,zero_add,Measure.sum_apply _ measurableSet_Ioi,
    tsum_eq_sum (s := hf.toFinset) (fun i hi => by
      rw [ite_eq_right (mt hf.mem_toFinset.mpr hi)]; simp)]
  refine ENNReal.sum_lt_top.mpr fun i hi => ?_
  have hi' := hf.mem_toFinset.mp hi
  have := (hl i hi').1.1
  rw [ite_eq_left hi']
  exact measure_lt_top _ _

def RankBound (E : Normal) : Prop :=
  ∀ i ∈ E.G.active, ∀ y > 0, supports (E.G.law i) y → (i ≠ 0 ∨ y ≠ E.d) →
    let f := E.G.beat i y
    f * max 0.150 (0.277/(1+1.085*f)) ≤ (E.G.law i).real (Iio y)

end Sharp.PS.Window
