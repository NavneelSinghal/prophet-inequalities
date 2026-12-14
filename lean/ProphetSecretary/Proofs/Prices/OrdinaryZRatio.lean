module

public import ProphetSecretary.Proofs.Prices.OrdinaryZClock
public import ProphetSecretary.Proofs.Prices.Conditional
import Mathlib.Tactic.Ring

/-! Identification of the conditional contributions in ran.tex:969–973.
Each pending label cancels once in the quotient of the two probabilities
of no success. The remaining factors refer precisely to labels that
arrived after the interval started. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.OrdinaryZ
open PS PS.Flow Conditional

structure Match (F E : Normal) (S : State) : Prop where
  old : (S : Set ℕ) ⊆ E.ordinary.active
  new : (S : Set ℕ) ⊆ F.G.active
  a : F.a = E.a
  running : F.G.J = E.ordinary.J
  bonus : F.G.bonus = E.ordinary.bonus
  stream : F.G.ν = E.ordinary.ν
  laws : ∀ i ∈ S, F.G.law i = E.ordinary.law i

variable {F E : Normal} {B Z ξ u : ℝ} {S A : State}

theorem Match.price (m : Match F E S) {T : Set ℕ} (ht : T ⊆ S) (t : ℝ) :
    F.G.v T t = E.ordinary.v T t := by
  apply Trial.equivalent_V
  · simp [Game.subset,inter_eq_right.mpr (ht.trans m.old),inter_eq_right.mpr (ht.trans m.new)]
  · exact congrArg (t * ·) m.running
  · exact m.bonus
  · exact congrArg (ENNReal.ofReal t • ·) m.stream
  · exact fun i hi => m.laws i (ht hi.2)

private theorem fail_fin (G : Game) (S : State) (ξ : ℝ) :
    fail G S ξ = exp (-ξ*G.ν.real univ) * ∏ i ∈ S, (G.law i).real {0} :=
  congrArg (_ * ·) (S.tprod_subtype (fun i => (G.law i).real {0}))

private theorem fail_pos (h : E.valid) (hS : (S:Set ℕ) ⊆ E.ordinary.active) (t : ℝ) :
    0 < fail E.ordinary S t := by
  rw [fail_fin]
  refine mul_pos (exp_pos _) (Finset.prod_pos fun i hi => ?_)
  rw [Approx.atom_zero ((Area.obound h).2.2.1 i (hS hi)).1]
  exact sub_pos.mpr (labels h i (hS hi)).1

private theorem product_eq (m : Match F E S) (hξ : ξ ∈ Ioc 0 1) (u : ℝ) (w : Sample) :
    let G := F.G.subset S ξ
    exp (-((1-u)*G.ν.real univ)) *
      (∏ i ∈ S, if 1-u < (w.1 i).1 then 1 else (G.law i).real {0}) *
      fail E.ordinary (G.pending w (1-u)) (ξ*u) = fail E.ordinary S ξ := by
  intro G
  let A := S.filter fun i => 1-u < (w.1 i).1
  have ha : G.pending w (1-u) = (A : Set ℕ) := by
    ext
    simp [Game.pending,A,show G.active = (S:Set ℕ) from active_subset m.new ξ]
  have hv : G.ν.real univ = ξ*E.ordinary.ν.real univ := by
    unfold G
    simp only [Game.subset,m.stream,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal hξ.1.le]
  rw [ha,hv,fail_fin,fail_fin,mul_mul_mul_comm,← exp_add]
  congr 1
  · congr 1
    ring
  unfold A
  rw [Finset.prod_filter,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : G.law i = E.ordinary.law i := m.laws i hi
  rw [hi']
  split <;> simp

private def net (E : Normal) (Z s : ℝ) (T : Set ℕ) :=
  let x := E.ordinary.v T s
  (pos (E.a-x) - Z*ind (x < E.a)) / fail E.ordinary T s

private theorem weighted_eq (h : E.valid) (m : Match F E S) (hξ : ξ ∈ Ioc 0 1)
    (u Z : ℝ) (w : Sample) :
    weighted F Z S ξ u w = fail E.ordinary S ξ *
      net E Z (ξ*u) ((F.G.subset S ξ).pending w (1-u)) := by
  let G := F.G.subset S ξ
  let T := G.pending w (1-u)
  have ht : T ⊆ S := fun _ hi => active_subset m.new ξ ▸ hi.1
  have hn : fail E.ordinary T (ξ*u) ≠ 0 := by
    let A := S.filter fun i => 1-u < (w.1 i).1
    have ha : T = (A:Set ℕ) := by
      ext
      simp [T,Game.pending,A,show G.active = (S:Set ℕ) from active_subset m.new ξ]
    rw [ha]
    exact (fail_pos h ((Finset.coe_subset.mpr (Finset.filter_subset _ _)).trans m.old) _).ne'
  simp only [weighted,m.a,net]
  rw [m.price ht,← product_eq m hξ u w,mul_assoc _ (fail E.ordinary _ _),mul_div_cancel₀ _ hn]

theorem clock_average (h : E.valid) (hf : regular F.G B) (m : Match F E S)
    (hξ : ξ ∈ Ioc 0 1) (hu : u ∈ Ioc 0 1) (Z : ℝ) :
    let P := gamePlan E ξ ξ
    (∫ w, weighted F Z S ξ u w ∂(F.G.subset S ξ).sample) =
      fail E.ordinary S ξ * (average S P.surplus u - Z * average S P.accept u) := by
  intro P
  simp_rw [weighted_eq h m hξ]
  rw [integral_const_mul]
  congr 1
  unfold Game.pending
  rw [active_subset m.new ξ,Percentile.pending_average (regular_subset hf S hξ).1 S hu]
  change avg S u (fun A => net E Z (ξ*u) A) =
    avg S u (fun A => P.surplus A u) - Z * avg S u (fun A => P.accept A u)
  rw [← avg_mul,← avg_sub]
  apply Finset.sum_congr rfl
  intro A hA
  have ht := (Finset.coe_subset.mpr (Finset.mem_powerset.mp hA)).trans m.old
  obtain ⟨ha,hb⟩ := Conditional.first h ht hξ hu
  simp only [net,sub_div,mul_div_assoc,ha,hb,P]

theorem single_ratio (h : E.valid) (hb : E.d < top E)
    (hf : regular F.G B) (m : Match F E S) (h₀ : 0 ∉ S) (hξ : ξ ∈ Ioc 0 1) :
    0 ≤ Trial.value F.G 0 (charge F (data E).Z) S ξ := by
  let P := gamePlan E ξ ξ
  have hg : P.Good S := gamePlan_good h m.old hξ hξ.1.le
  have he : (∫ u in (0:ℝ)..1, ∫ w, weighted F (data E).Z S ξ u w ∂(F.G.subset S ξ).sample) =
      ∫ u in (0:ℝ)..1, fail E.ordinary S ξ *
        (average S P.surplus u - (data E).Z * average S P.accept u) := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun u hu => ?_)
    rw [uIoc_of_le zero_le_one] at hu
    exact clock_average h hf m hξ hu _
  rw [single_clock hf m.new h₀ hξ,he,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Plan.A_int hg) ((Plan.R_int hg).const_mul _),
    intervalIntegral.integral_const_mul]
  have hr := conditional_ratio_verified E h hb S m.old ξ hξ
  have hh (A : State) (hA : A ⊆ S) (u : ℝ) (hu : u ∈ Ioc 0 1) :=
    Conditional.first h ((Finset.coe_subset.mpr hA).trans m.old) hξ hu
  rw [change_clock h m.old hξ _ P.accept (fun A hA u hu => (hh A hA u hu).1),
    change_clock h m.old hξ _ P.surplus (fun A hA u hu => (hh A hA u hu).2),mul_left_comm] at hr
  exact mul_nonneg hξ.1.le (mul_nonneg (fail_pos h m.old ξ).le
    (sub_nonneg.mpr (le_of_mul_le_mul_left hr hξ.1)))

end Sharp.Prices.OrdinaryZ
