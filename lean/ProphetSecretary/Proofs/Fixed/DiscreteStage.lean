module

public import ProphetSecretary.Proofs.Fixed.DiscretePass
public import ProphetSecretary.Proofs.Fixed.DiscreteDirect
public import ProphetSecretary.Proofs.Fixed.RawMoment
public import ProphetSecretary.Proofs.Fixed.RawCutoff
public import ProphetSecretary.Proofs.Fixed.CentralFinite
public import ProphetSecretary.Proofs.Fixed.RaisedPlan
public import ProphetSecretary.Proofs.Fixed.RaisedScale
public import ProphetSecretary.Proofs.Fixed.RaisedRoot
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed.Discrete
open Game PS Prices
variable {E : Normal} {x : ℝ} {i n : ℕ}

theorem compare (hcomp : Central.Comparison) (hdir : DirectCheck) (hl : 0.72 ≤ C)
    (F : Reduction) (h : F.base) (hp : F.linearPlan) (hb : F.d < F.E.B F.labels 1)
    (hd : 0.72*exp (-F.l) ≤ F.d) (hc : F.bounded (Hcap F.l F.d))
    (ht : ∀ᵐ y ∂F.logTotal, y-F.d ≤ Hcap F.l F.d) (hr : F.a ∈ Icc 0.1 0.9) :
    C*F.E.G.P + 0.000001 * (∑' i : F.labels, F.E.pᵢ i * F.E.kᵢ i) ≤ F.E.G.V := by
  by_cases ha : directRange F.l F.a
  · exact direct_case hdir F h hp hb hd hc hr ha
  have hm : F.l ∈ Icc 0.04 0.65 := h.2.2.2.2.2.2.1
  have hl' : F.l ∈ Icc 0.04 0.455 :=
    ⟨hm.1,le_of_not_gt fun h' => ha (.inr ⟨⟨h'.le,hm.2⟩,hr⟩)⟩
  have ha' : F.a ∈ Icc 0.565 0.64 :=
    ⟨le_of_not_gt fun h' => ha (.inl ⟨hl',.inl ⟨hr.1,h'.le⟩⟩),
     le_of_not_gt fun h' => ha (.inl ⟨hl',.inr ⟨h'.le,hr.2⟩⟩)⟩
  obtain ⟨a,z,G,hR,hz,hs,he,hG,hB⟩ := raised_scale h hp hl' ha' hd hc ht (raised_root hl')
  obtain ⟨p,hL,he',hν,hv⟩ := raised_plan h hR hz hs he hG hB
  let L := {F with G := G, plan := p}
  have ee : L.a = a := he'
  rw [← ee] at hR hz hs hν hB
  exact Central.finite (F := L) (ν := Central.liftLaw L z) (z := z) PS.first_offer hl hcomp hL hR hz hs hν rfl hb hB hv

set_option maxHeartbeats 800000 in
theorem finite_stage (hcomp : Central.Comparison) (hdir : DirectCheck)
    (h : E.valid) (hd : E.constant) (hl : E.rate ∈ Icc 0.04 0.65)
    (hc : 0.72 ≤ c) (hn : 1 ≤ n) (hv : E.d < (approx E n).V) :
    C * (row E n).G.P + 0.000001 * (∑' i, loss (row E n) i) ≤ (row E n).G.V := by
  let L := row E n
  obtain ⟨hm,hu,hg,a,ha,he⟩ := raw_cutoff h hd hl hc
  obtain ⟨μ,hμ⟩ := log_laws_exist (E := L) (row_bound h hn) (Area.d_pos h).le
    (fun i hi => ⟨(labels h hn i hi).1.2,(labels h hn i hi).2⟩)
  let F : Reduction := ⟨L,μ,rawG E,affine E.rate a⟩
  have hr : F.l = E.rate := rate h hn
  have hf : F.base := by
    refine ⟨unit h hn,rfl,row_finite E n,main_active E n,hd,Area.d_pos (E:=E) h,hr.symm ▸ hl,
      ⟨?_,?_⟩,hg,?_,?_⟩
    · exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.1) ha.1
    · exact ha.2.trans_lt (by norm_num)
    · rw [hr]
      exact he
    · intro i hi
      obtain ⟨hw,hl',hy,_⟩ := hμ i hi
      exact ⟨(labels h hn i hi).1,(labels h hn i hi).2,hw,hl',hy⟩
  have hs : ∀ᵐ y ∂F.logTotal, y ≤ E.G.V := by
    rw [Reduction.logTotal, Measure.ae_sum_iff]
    exact fun i => (hμ i i.property).2.2.2.2
  have hp : F.linearPlan := by
    constructor
    · rw [hr]; rfl
    · rw [raw_moment hf (E:=E) h rfl (law h hn) hs]
      rfl
  have hd' : F.d = E.d := rfl
  refine compare hcomp hdir (hc.trans PS.first_bound.2.1) F hf hp (B_lt (E:=E) h hn hv)
    (by rw [hr,hd']; exact hm) ?_ ?_ ha
  · rw [hr,hd']
    intro i hi
    exact ((row_bound h hn).2.2.1 i hi.1).2.mono fun _ hy => (sub_le_sub_right hy _).trans hu
  · rw [hr,hd']
    exact hs.mono fun _ hy => (sub_le_sub_right hy _).trans hu

theorem verified (hcomp : Central.Comparison) (hdir : DirectCheck)
    (h : E.valid) (hd : E.constant) (hl : E.rate ∈ Icc 0.04 0.65) (hc : 0.72 ≤ c) :
    C * E.G.P + 0.000001 * (∑' i : E.ordinary.active, E.pᵢ i * E.kᵢ i) ≤ E.G.V := by
  apply passage h
  filter_upwards [eventually_ge_atTop 1,Density.eventually_top h] with n hn ht
  exact finite_stage hcomp hdir h hd hl hc hn
    ((le_csSup ⟨E.G.V,fun x hx => Measure.support_subset_of_isClosed isClosed_Iic
      ((Area.bound h).2.2.1 0 (Area.active h)).2 (Cal.support_iff.mp hx)⟩
      (show E.d ∈ {x | supports E.D x} from Area.d_support h)).trans_lt ht)


end Sharp.Fixed.Discrete
