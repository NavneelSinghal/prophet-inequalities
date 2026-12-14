module

public import ProphetSecretary.Proofs.IID.MiddleArcsGlue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Transform the normalized equations to the two physical rank intervals. -/
@[expose] public section
noncomputable section
open Real Set Filter
open scoped Topology
namespace Sharp.IID.Middle.Arcs

variable {l v d : ℝ} {f g : ℝ → ℝ}

variable (a : Arcs l)

def θ := glue l a.T₁ a.T₂
def k := glue l a.k₁ a.k₂
def Z := glue l a.Z₁ a.Z₂
def S (l : ℝ) := glue l (fun _ => 0) σ
def slope (l : ℝ) (v : ℝ) := if v ≤ l-δ then 0 else σ' (right l v)/δ

theorem T₁mono : StrictMonoOn a.T₁ (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun r hr => (a.first r hr).1.continuousWithinAt) ?_
  intro r hr
  have hc := interior_subset hr
  rw [((a.first r hc).1.hasDerivAt (mem_interior_iff_mem_nhds.mp hr)).deriv]
  have h := a.first_range r hc
  exact div_pos (div_pos (mul_pos (mul_pos a.cp (by norm_num [lower])) (exp_pos _))
    (sub_pos.mpr h.1)) h.2

theorem T₂mono : StrictMonoOn a.T₂ (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun r hr => (a.second r hr).1.continuousWithinAt) ?_
  intro r hr
  have hc := interior_subset hr
  rw [((a.second r hc).1.hasDerivAt (mem_interior_iff_mem_nhds.mp hr)).deriv]
  have h := a.second_range r hc
  rw [interior_Icc] at hr
  exact div_pos (div_pos (a.speed r hr) (sub_pos.mpr h.1)) h.2

theorem Smono (hp : 0 < l-δ) : StrictMonoOn (S l) (Icc (l-δ) l) := by
  intro x hx y hy hxy
  unfold S
  rw [glue_right' hp σ_zero.symm hx.1,glue_right' hp σ_zero.symm hy.1]
  exact right_mono l σ_mono hx hy hxy

theorem range (hv : v ∈ Icc 0 l) : a.θ v < 1 ∧ 0 < a.k v := by
  unfold θ k
  rcases le_or_gt v (l-δ) with h|h
  · rw [glue_left h,glue_left h]
    exact a.first_range _ (left_map a.cp ⟨hv.1,h⟩)
  rw [glue_right h,glue_right h]
  exact a.second_range _ (right_map l ⟨h.le,hv.2⟩)

theorem ode (hv : v ∈ Ioo 0 l) (hne : v ≠ l-δ) :
    let ω := (lower * exp (-v) - (a.P ∘ right l) v * slope l v) / (1 - a.θ v)
    HasDerivAt (S l) (slope l v) v ∧ HasDerivAt a.θ (ω / a.k v) v ∧
    HasDerivAt a.k (-v * ω) v ∧
    HasDerivAt a.Z (ω * exp (l*a.θ v) +
      (l-v)*exp (l*S l v)*(a.P ∘ right l) v*slope l v) v := by
  unfold θ k Z S slope
  rcases lt_or_gt_of_ne hne with h|h
  · have hi : v ∈ Ioo 0 (l-δ) := ⟨hv.1,h⟩
    obtain ⟨dt,dk,dz⟩ := a.first _ (Ioo_subset_Icc_self (left_in a.cp hi))
    rw [left_eq a.cp] at dt dk dz
    simp only [ite_eq_left h.le,glue_left h.le,mul_zero,sub_zero,add_zero]
    refine ⟨?_,?_,?_,?_⟩
    · have hd := glue_left_deriv a.cp hi (hasDerivAt_const _ (0:ℝ)).hasDerivWithinAt σ
      rwa [zero_div] at hd
    · convert glue_left_deriv a.cp hi dt a.T₂ using 1
      rw [eq_div_iff a.cp.ne']
      ring
    · convert glue_left_deriv a.cp hi dk a.k₂ using 1
      rw [eq_div_iff a.cp.ne']
      ring
    · convert glue_left_deriv a.cp hi dz a.Z₂ using 1
      rw [eq_div_iff a.cp.ne']
      ring
  · have hi : v ∈ Ioo (l-δ) l := ⟨h,hv.2⟩
    obtain ⟨dt,dk,dz,_⟩ := a.second _ (Ioo_subset_Icc_self (right_in hi))
    rw [right_eq] at dt dk dz
    simp only [ite_eq_right h.not_ge,glue_right h,Function.comp_apply]
    refine ⟨glue_right_deriv hi (σ_deriv _).hasDerivWithinAt _,?_,?_,?_⟩
    · convert glue_right_deriv hi dt a.T₁ using 1
      rw [eq_div_iff δ_pos.ne']
      have hm := div_mul_cancel₀ (σ' (right l v)) δ_pos.ne'
      linear_combination -(a.P (right l v) / (1-a.T₂ (right l v)) / a.k₂ (right l v))*hm
    · convert glue_right_deriv hi dk a.k₁ using 1
      rw [eq_div_iff δ_pos.ne']
      have hm := div_mul_cancel₀ (σ' (right l v)) δ_pos.ne'
      linear_combination (v*a.P (right l v)/(1-a.T₂ (right l v)))*hm
    · convert glue_right_deriv hi dz a.Z₁ using 1
      rw [eq_div_iff δ_pos.ne']
      have hm := div_mul_cancel₀ (σ' (right l v)) δ_pos.ne'
      linear_combination ((l-v)*exp (l*σ (right l v))*a.P (right l v) -
        a.P (right l v)/(1-a.T₂ (right l v))*exp (l*a.T₂ (right l v)))*hm


theorem early (hv : v ∈ Ioo (l-δ) l) :
    HasDerivAt (a.B ∘ right l) (slope l v*(1-S l v)*(a.K ∘ right l) v*
      exp ((a.B ∘ right l) v)/lower) v ∧
    HasDerivAt (a.K ∘ right l) (-slope l v*(a.B ∘ right l) v*(a.K ∘ right l) v) v ∧
    HasDerivAt (a.P ∘ right l) (slope l v*((a.K ∘ right l) v-v*(a.P ∘ right l) v)) v := by
  obtain ⟨_,_,_,db,dk,dp⟩ := a.second _ (Ioo_subset_Icc_self (right_in hv))
  rw [right_eq] at dp
  simp only [S,slope,ite_eq_right hv.1.not_ge,glue_right hv.1,Function.comp_apply]
  refine ⟨?_,?_,?_⟩
  · convert right_deriv hv db using 1
    ring
  · convert right_deriv hv dk using 1
    ring
  · convert right_deriv hv dp using 1
    ring

def toPath : Path l (l-δ) where
  θ := a.θ
  S := S l
  k := a.k
  Z := a.Z
  B := a.B ∘ right l
  K := a.K ∘ right l
  P := a.P ∘ right l
  cp := a.cp
  cl := sub_lt_self _ δ_pos
  θc := glue_cont a.cp a.Tjoin
    (fun r hr => (a.first r hr).1.continuousWithinAt)
    (fun r hr => (a.second r hr).1.continuousWithinAt)
  Sc := glue_cont a.cp σ_zero.symm continuousOn_const
    (fun r _ => (σ_deriv r).continuousAt.continuousWithinAt)
  kc := glue_cont a.cp a.kjoin
    (fun r hr => (a.first r hr).2.1.continuousWithinAt)
    (fun r hr => (a.second r hr).2.1.continuousWithinAt)
  Zc := glue_cont a.cp a.Zjoin
    (fun r hr => (a.first r hr).2.2.continuousWithinAt)
    (fun r hr => (a.second r hr).2.2.1.continuousWithinAt)
  Bc := right_cont l (fun r hr => (a.second r hr).2.2.2.1.continuousWithinAt)
  Kc := right_cont l (fun r hr => (a.second r hr).2.2.2.2.1.continuousWithinAt)
  Pc := right_cont l (fun r hr => (a.second r hr).2.2.2.2.2.continuousWithinAt)
  θ0 := (glue_start a.cp _ _).trans a.T₀
  k0 := (glue_start a.cp _ _).trans a.k₀
  Z0 := (glue_start a.cp _ _).trans a.Z₀
  B0 := by rw [Function.comp_apply,right_start,a.B₀]
  K0 := by rw [Function.comp_apply,right_start,a.K₀]
  P0 := by rw [Function.comp_apply,right_start,a.P₀]
  S0 := fun _ hv => glue_left hv.2 _ _
  θmono := glue_mono a.cp a.Tjoin a.T₁mono a.T₂mono
  Smono := Smono a.cp
  θu := fun _ hv => (a.range hv).1
  kp := fun _ hv => (a.range hv).2
  sep := by rw [S,glue_end,σ_one,θ,glue_mid a.cp]; exact a.sep
  χu := by rw [θ,k,glue_end,glue_end]; exact a.χu
  slope := slope l
  off := fun _ hv => ite_eq_left hv.2.le
  ode := fun _ hv hne => a.ode hv hne
  early := fun _ hv => a.early hv

theorem toPath_H : a.toPath.H = a.H := by
  simp only [Path.H,toPath,H,Z,k,θ,glue_end]

theorem path : Nonempty {p : Path l (l-δ) // p.H = a.H} := ⟨a.toPath,a.toPath_H⟩

end Sharp.IID.Middle.Arcs
