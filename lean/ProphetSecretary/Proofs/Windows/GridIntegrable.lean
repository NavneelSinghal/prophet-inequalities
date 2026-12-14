module

public import ProphetSecretary.Proofs.Windows.GridBounded

/-! Integrability of the actual residual, including its nonconstant endpoints. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Grid
open Variation

variable {a : Test} {D : Bool} {ρ Y w z : Fn} {q t x y b c : ℝ} {i j k : ℕ}

lemma K_meas {p : Weights} (hH : Measurable p.H) (hw : Measurable w)
    (hy : Measurable Y) (hz : Measurable z) :
    Measurable fun x => K p w (z x) (Y x) := by
  have hm : Measurable (fun r : ℝ × ℝ => ζ w (z r.1) (Y r.1) r.2) := by
    refine measurable_const.sub ((hz.comp measurable_fst).mul ?_)
    exact moving (F := fun _ y => w y) measurable_snd (hy.comp measurable_fst)
      (hw.comp measurable_snd)
  unfold K
  dsimp only
  exact ((hH.comp hy).add (((hz.mul (hw.comp hy))).mul (moving
    (F := fun x y => p.H y / ζ w (z x) (Y x) y ^ 2)
    measurable_const hy (by
      exact (hH.comp measurable_snd).div (hm.pow_const (2:ℕ)))))).div
      (measurable_const.add ((hz.mul (hw.comp hy)).mul (moving
        (F := fun x y => 1 / ζ w (z x) (Y x) y ^ 2)
        measurable_const hy (by exact (measurable_const (a := (1:ℝ))).div (hm.pow_const (2:ℕ))))))

lemma mul_unit (hx : x ∈ unit) (hy : y ∈ unit) : x*y ∈ unit :=
  ⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

lemma one_sub (hx : x ∈ unit) : 1-x ∈ unit :=
  ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

lemma sub_unit (hx : x ∈ unit) : Icc (1-x) 1 ⊆ unit :=
  Icc_subset_Icc (one_sub hx).1 le_rfl

namespace Input
variable (s : Input a D ρ Y q)
include s

lemma positive (hx : x ∈ unit) : Single.Positive a.p.L (ρ x) (Y x) := by
  have h : MonotoneOn (ζ a.p.L (ρ x) (Y x)) (Icc 0 (Y x)) :=
    Single.zeta_mono s.hp.1.1 (fun _ hz => (s.L hz).le) (s.prob hx).1 (s.ym hx)
  refine ⟨s.hp.1.1,(s.prob hx).1,s.ym hx,fun _ => s.L,?_⟩
  intro z hz
  exact (sub_pos.mpr ((s.feas _ hx).2.1.trans_lt s.hg.2)).trans_le
    (h (left_mem_Icc.mpr (s.ym hx).1) hz hz.1)

lemma K_reg : Reg (fun x => K a.p a.p.L (ρ x) (Y x)) := by
  let p := a.p
  have hw : Measurable p.H := by
    have H : p.H = fun y => ∫ z in (0:ℝ)..y, a.p.W z := rfl
    rw [H]
    exact moving (F := fun _ z => a.p.W z) measurable_const measurable_id
      (s.hp.2.2.2.2.1.2.comp measurable_snd)
  have he := K_meas hw (ext_cont s.hp.1.1).measurable s.meas s.ext_meas
  refine Reg.of_global he ?_ ⟨|a.p.H 1|,?_⟩
  · intro x hx
    dsimp
    rw [ext_eq hx]
    have hz (y) (hy : y ∈ uIcc 0 (Y x)) :
        ζ (ext a.p.L) (ρ x) (Y x) y = ζ a.p.L (ρ x) (Y x) y := by
      rw [uIcc_of_le (s.ym hx).1] at hy
      unfold ζ
      congr 2
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hy.2]
      exact fun _ hr => ext_eq ⟨hy.1.trans hr.1,hr.2.trans (s.ym hx).2⟩ _
    unfold K
    dsimp only
    rw [ext_eq (s.ym hx)]
    have he₁ : (∫ y in (0:ℝ)..Y x, p.H y / ζ (ext a.p.L) (ρ x) (Y x) y ^ 2) =
        ∫ y in (0:ℝ)..Y x, a.p.H y / ζ a.p.L (ρ x) (Y x) y ^ 2 := by
      apply intervalIntegral.integral_congr
      intro y hy
      dsimp
      rw [hz y hy]
    have he₂ : (∫ y in (0:ℝ)..Y x, 1 / ζ (ext a.p.L) (ρ x) (Y x) y ^ 2) =
        ∫ y in (0:ℝ)..Y x, 1 / ζ a.p.L (ρ x) (Y x) y ^ 2 := by
      apply intervalIntegral.integral_congr
      intro y hy
      dsimp
      rw [hz y hy]
    rw [he₁,he₂]
  · intro x hx
    obtain ⟨hl,hu⟩ := (s.positive hx).K_between s.hp
    rw [show a.p.H 0 = 0 by simp [Weights.H]] at hl
    rw [abs_of_nonneg hl]
    exact (hu.trans (Single.H_mono s.hp (s.ym hx) ⟨zero_le_one,le_rfl⟩ (s.ym hx).2)).trans
      (le_abs_self _)

lemma J_reg : Reg (fun x => J a x (ρ x)) := by
  have hZ : ContinuousOn a.p.Z unit := (Single.H_cont s.hp).add s.hp.2.2.2.2.2.2.1.1
  obtain ⟨K,hK⟩ := (Reg.of_cont hZ).bd
  have hm := moving (F := fun x y => ext a.p.Z (x*y)) ((measurable_const (a := (1:ℝ))).sub s.ext_meas)
    (measurable_const (a := (1:ℝ))) ((ext_cont hZ).measurable.comp
      (measurable_fst.mul measurable_snd))
  refine Reg.of_global hm ?_ ⟨K,?_⟩
  · intro x hx
    dsimp [J]
    rw [ext_eq hx]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (one_sub (s.prob hx)).2]
    exact fun y hy => ext_eq (mul_unit hx (sub_unit (s.prob hx) hy)) _
  · intro x hx
    have hp := s.prob hx
    have h₀ := (abs_nonneg _).trans (hK 1 ⟨zero_le_one,le_rfl⟩)
    exact (abs_int (one_sub hp).2 (fun y hy => hK _ (mul_unit hx (sub_unit hp hy)))).trans
      (by rw [sub_sub_cancel]; exact mul_le_of_le_one_right h₀ hp.2)

lemma cost_int : IntervalIntegrable (cost a D ρ Y) volume 0 1 := by
  have hL := Reg.of_comp s.hp.1.1 s.meas (show MapsTo Y unit unit from fun _ => s.ym)
  have hpre := (Reg.primitive s.wr_int).sub ((Reg.primitive s.omega_int).mul s.reg)
  have hK := s.reg.mul s.K_reg
  have hc := hK.sub ((s.reg.mul hL).mul hpre)
  let r := if D then a.star else 0
  have hind : Reg (fun t => ind (t < r)) :=
    ⟨(Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const).aemeasurable,1,fun t _ => by unfold ind; split <;> simp⟩
  have h := (hc.sub ((hind.mul s.reg).mul s.K_reg)).sub s.J_reg
  apply h.int.congr_ae
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  dsimp [cost,contributionBound,J]
  rw [s.prefix_eq (Ioc_subset_Icc_self ht)]
  
end Input
end Sharp.Windows.Grid
