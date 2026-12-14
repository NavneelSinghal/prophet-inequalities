module

public import ProphetSecretary.Proofs.Windows.StripStar
public import ProphetSecretary.Proofs.Windows.GridCells
import all ProphetSecretary.Proofs.Windows.DeductCut

/-! The distinguished constant tail in verify.cpp, lines 183–213.
The upper bracket gives a common height. The lower bracket suffices
for estimating the amount by which the integral falls below it. -/
@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace Sharp.Windows.StripDP.Prefix
open Variation Single

variable {a : Test} {l h : ℝ} {u : Cut}

theorem slice (ha : a.valid) :
    ∃ u : Cut, u.solves (fun _ => 1) a.p.L a.star ∧
      Slice (fun _ => 1) a.p.L (a.p.L 0) a.star u := by
  have v : Grid.Valid a := ⟨ha⟩
  have hz : (0:ℝ) ∈ unit := ⟨le_rfl,zero_le_one⟩
  have d : Data (fun _ => 1) a.p.L (a.p.L 0) :=
    ⟨antitone_const,fun _ => ⟨zero_le_one,le_rfl⟩,v.hp.1.1,v.hp.2.2.1,
     fun _ hx => ⟨v.L hx,v.hp.2.2.1 hz hx hx.1⟩,v.L hz⟩
  obtain ⟨u,hu,_⟩ := d.exists_state (Deduct.star_mem ha) (le_refl 0)
  exact ⟨u,hu.solves d,⟨d,hu⟩⟩

theorem zero (ha : a.valid) (ht : a.star = 0) :
    ∃ u : Cut, u.solves (fun _ => 1) a.p.L a.star ∧
      (∫ x in (0:ℝ)..a.star, a.p.H (u.Y x)) = 0 := by
  obtain ⟨u,hu,_⟩ := slice ha
  exact ⟨u,hu,by rw [ht,intervalIntegral.integral_same]⟩

theorem loss_eq (ha : a.valid) (s : Slice (fun _ => 1) a.p.L (a.p.L 0) a.star u)
    (h : ℝ) :
    a.star*a.p.H h - (∫ x in (0:ℝ)..a.star, a.p.H (u.Y x)) =
      ∫ y in (0:ℝ)..u.Y a.star, (a.p.H h-a.p.H y)/ζ a.p.L 1 (u.Y a.star) y := by
  have hc : ContinuousOn (fun x => a.p.H (u.Y x)) (Icc 0 a.star) :=
    (H_cont ha.2.2.2.1).comp s.state.cont s.state.maps
  have he : a.star*a.p.H h = ∫ _ in (0:ℝ)..a.star, a.p.H h := by
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  rw [he,← intervalIntegral.integral_sub intervalIntegrable_const
      (hc.intervalIntegrable_of_Icc s.ht.1),
    ← s.subst_zero (fun y => (a.p.H h-a.p.H y)/ζ a.p.L 1 (u.Y a.star) y)
      (right_mem_Icc.mpr s.ht.1)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le s.ht.1]
  intro x hx
  dsimp only
  rw [← Deduct.constant_slope s hx,div_mul_cancel₀ _ (s.state.pos hx).ne']

theorem loss_le (ha : a.valid) {Y : ℝ} (hp : Positive a.p.L 1 Y)
    (hl : l ∈ Icc 0 Y) (hy : Y ≤ h) (hh : h ∈ unit) :
    (∫ y in (0:ℝ)..l, (a.p.H h-a.p.H y)/ζ a.p.L 1 l y) ≤
      ∫ y in (0:ℝ)..Y, (a.p.H h-a.p.H y)/ζ a.p.L 1 Y y := by
  have v : Grid.Valid a := ⟨ha⟩
  have hn (y : ℝ) (hy' : y ∈ Icc 0 Y) : 0 ≤ a.p.H h-a.p.H y :=
    sub_nonneg.mpr (H_mono v.hp (hp.sub hy') hh (hy'.2.trans hy))
  have hi {x : ℝ} (hx : Positive a.p.L 1 x) : ContinuousOn
      (fun y => (a.p.H h-a.p.H y)/ζ a.p.L 1 x y) (Icc 0 x) :=
    (continuousOn_const.sub ((H_cont v.hp).mono hx.sub)).div hx.zcont
      (fun _ hz => (hx.zpos _ hz).ne')
  have hp' := Star.positive_of_le hp.cont hp.pos hp (fun _ _ => le_rfl) hl
  have hs : Icc (0:ℝ) l ⊆ Icc 0 Y := Icc_subset_Icc le_rfl hl.2
  refine (intervalIntegral.integral_mono_on hl.1
    ((hi hp').intervalIntegrable_of_Icc hl.1)
    (((hi hp).mono hs).intervalIntegrable_of_Icc hl.1) ?_).trans
    (intervalIntegral.integral_mono_interval le_rfl hl.1 hl.2 ?_
      ((hi hp).intervalIntegrable_of_Icc hp.hy.1))
  · exact fun _ hz => div_le_div_of_nonneg_left (hn _ (hs hz)) (hp.zpos _ (hs hz))
      (Star.zeta_compare hp.cont hp (fun _ _ => le_rfl) hl hz)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy'
    have hz := Ioc_subset_Icc_self hy'
    exact div_nonneg (hn y hz) (hp.zpos y hz).le

/-- Only the lower endpoint needs an unconditional positivity check.
A nonpositive denominator at the upper endpoint already puts the cut
strictly to its left. -/
theorem bound_of_left (ha : a.valid) (hl : l ∈ Icc 0 h) (hh : h ∈ unit)
    (hz : 0 < ζ a.p.L 1 l 0) (htl : Star.theta a.p.L l ≤ a.star)
    (hth : 0 < ζ a.p.L 1 h 0 → a.star ≤ Star.theta a.p.L h) :
    ∃ u : Cut, u.solves (fun _ => 1) a.p.L a.star ∧
      (∫ x in (0:ℝ)..a.star, a.p.H (u.Y x)) ≤ a.star*a.p.H h -
        ∫ y in (0:ℝ)..l, (a.p.H h-a.p.H y)/ζ a.p.L 1 l y := by
  obtain ⟨u,hu,s⟩ := slice ha
  have hp : Positive a.p.L 1 (u.Y a.star) := s.positive
  have hlu : l ∈ unit := ⟨hl.1,hl.2.trans hh.2⟩
  have hm := zeta_mono hp.cont (fun z hz => (hp.pos z hz).le) zero_le_one hlu
  have hp' : Positive a.p.L 1 l :=
    ⟨hp.cont,zero_le_one,hlu,hp.pos,
      fun _ hy => hz.trans_le (hm (left_mem_Icc.mpr hl.1) hy hy.1)⟩
  have he := Star.time_eq s
  have hy₀ : l ≤ u.Y a.star := le_of_not_gt fun hlt =>
    (Star.theta_lt hp hp' (fun _ _ => le_rfl) hlt).not_ge (htl.trans_eq he.symm)
  have hy₁ : u.Y a.star ≤ h := by
    by_contra! hlt
    have hh' := Star.positive_of_le hp.cont hp.pos hp (fun _ _ => le_rfl)
      (show h ∈ Icc 0 (u.Y a.star) from ⟨hh.1,hlt.le⟩)
    exact (Star.theta_lt hh' hp (fun _ _ => le_rfl) hlt).not_ge
      (he.le.trans (hth (hh'.zpos _ (left_mem_Icc.mpr hh.1))))
  refine ⟨u,hu,?_⟩
  rw [le_sub_comm,loss_eq ha s]
  exact loss_le ha hp ⟨hl.1,hy₀⟩ hy₁ hh

theorem bound (ha : a.valid) (hl : l ∈ Icc 0 h) (hh : h ∈ unit)
    (hz : 0 < ζ a.p.L 1 h 0) (htl : Star.theta a.p.L l ≤ a.star)
    (hth : a.star ≤ Star.theta a.p.L h) :
    ∃ u : Cut, u.solves (fun _ => 1) a.p.L a.star ∧
      (∫ x in (0:ℝ)..a.star, a.p.H (u.Y x)) ≤ a.star*a.p.H h -
        ∫ y in (0:ℝ)..l, (a.p.H h-a.p.H y)/ζ a.p.L 1 l y := by
  have v : Grid.Valid a := ⟨ha⟩
  have hm := zeta_mono v.hp.1.1 (fun _ hx => (v.L hx).le) zero_le_one hh
  have hp : Positive a.p.L 1 h :=
    ⟨v.hp.1.1,zero_le_one,hh,fun _ hx => v.L hx,
      fun _ hy => hz.trans_le (hm (left_mem_Icc.mpr hh.1) hy hy.1)⟩
  have hp' := Star.positive_of_le hp.cont hp.pos hp (fun _ _ => le_rfl) hl
  exact bound_of_left ha hl hh (hp'.zpos _ (left_mem_Icc.mpr hl.1)) htl (fun _ => hth)

end Sharp.Windows.StripDP.Prefix

