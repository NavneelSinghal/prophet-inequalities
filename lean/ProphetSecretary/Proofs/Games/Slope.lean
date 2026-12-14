module

public import ProphetSecretary.Proofs.Games.Dilation
public import ProphetSecretary.Proofs.Games.CutOptimal
public import ProphetSecretary.Proofs.Games.RejectZero

/-! Uniform strict growth of continuation values and its consequences. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Time
open Game
variable {G : Game} {B s₀ : ℝ}

def slope (G : Game) (s₀ : ℝ) :=
  ∃ κ > (0:ℝ), ∀ S ⊆ G.active, ∀ s ∈ Ioc (0:ℝ) 1,
    s₀ ≤ s → ∀ t ∈ Ioc s 1, κ*(t-s) ≤ G.v S t-G.v S s

theorem of_duration (h : G.bounded B) (hJ : 0 < G.J) {d : ℝ} (hd : 0 < d)
    (hu : ∀ (S : Set ℕ) (s : ℝ), s ∈ Ioc (0:ℝ) 1 → s₀ ≤ s →
      let F := G.subset S s
      ∀ r : Policy, F.Legal r → ∃ r', F.Legal r' ∧ F.value r ≤ F.value r' ∧
        d ≤ ∫ z, elapsed (F.play r' z) ∂uniform.prod F.sample) : slope G s₀ := by
  refine ⟨G.J*d,mul_pos hJ hd,fun S _ s hs h₀ t ht => ?_⟩
  rw [le_sub_comm]
  let F := G.subset S s
  change F.V ≤ _
  refine csSup_le ⟨_,wait,F.wait_legal,rfl⟩ ?_
  rintro _ ⟨r,hr,rfl⟩
  obtain ⟨r',hr',hv,he⟩ := hu S s hs h₀ r hr
  have hp := mul_le_mul_of_nonneg_left he
    (mul_nonneg (sub_nonneg.mpr ht.1.le) hJ.le)
  rw [le_sub_iff_add_le]
  exact (add_le_add hv ((show G.J*d*(t-s) = (t-s)*G.J*d by ring).le.trans hp)).trans
    (Thin.dilation h S hs ht hr')

theorem positive (h : G.bounded B) (hJ : 0 < G.J) (hb : G.bonus = 0)
    (hs₀ : s₀ ∈ Ioo (0:ℝ) 1) : slope G s₀ := by
  obtain ⟨d,hd,hu⟩ := duration_lower h hJ hb hs₀
  refine of_duration h hJ hd ?_
  intro S s hs h₀ F r hr
  by_cases hv : G.J*s₀/2 ≤ F.value r
  · exact ⟨r,hr,le_rfl,hu S s hs h₀ r hr hv⟩
  have hf : F.bounded B := bounded_subset h S ⟨hs.1.le,hs.2⟩
  have hw : G.J*s₀/2 ≤ F.value wait := by
    rw [wait_value hf,show F.bonus = 0 from hb,add_zero]
    change G.J*s₀/2 ≤ s*G.J
    nlinarith only [mul_le_mul_of_nonneg_left h₀ hJ.le,mul_nonneg hJ.le hs₀.1.le]
  exact ⟨wait,F.wait_legal,(not_le.mp hv).le.trans hw,hu S s hs h₀ wait F.wait_legal hw⟩

theorem finite (h : G.bounded B) (hJ : 0 < G.J) (hb : G.bonus = 0)
    (hf : G.finiteCount) : slope G 0 := by
  obtain ⟨d,hd,hu⟩ := duration_lower_finite h hf
  refine of_duration h hJ hd ?_
  intro S s hs _ F r hr
  obtain ⟨r',hr',hv,he⟩ := reject_zero (bounded_subset h S ⟨hs.1.le,hs.2⟩) hb hr
  exact ⟨r',hr',hv,hu S s hs r' hr' he⟩

theorem strict (h : G.bounded B) (hJ : 0 < G.J) (hb : G.bonus = 0)
    (S : Set ℕ) (hS : S ⊆ G.active) : StrictMonoOn (G.v S) (Ioc 0 1) := by
  intro s hs t ht hst
  obtain ⟨κ,hκ,hu⟩ := positive h hJ hb (s₀:=s) ⟨hs.1,hst.trans_le ht.2⟩
  exact sub_pos.mp ((mul_pos hκ (sub_pos.mpr hst)).trans_le
    (hu S hS s hs le_rfl t ⟨hst,ht.2⟩))

theorem no_ties (h : G.bounded B) (hJ : 0 < G.J) (hb : G.bonus = 0) :
    ∀ᵐ w ∂G.sample, ∀ e ∈ G.events w, amount e ≠ Cut.priceAt G w e :=
  Game.no_ties h (strict h hJ hb) (Cut.measurable_v h hb)

end Sharp.PS.Time
