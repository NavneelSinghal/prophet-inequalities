module

public import ProphetSecretary.Proofs.Windows.StripExactData

/-! Exact rational version of Node.check_shape in tools/window_initial.py.
The endpoint and vertex tests concern the quadratic part. When k < 1
the logarithmic part also requires the two tail comparisons. -/

@[expose] public section
open Real Set
namespace Sharp.Windows.Strip.Exact.Node

def shapeOK (n : Node) : Bool :=
  let c := n.b*n.y-n.M
  let p := 1-n.y/n.k
  let diff := fun r => (p+n.A*((r+n.y)/2-n.k))*(r+c*(r-n.y)) - (1-n.M)*(r-n.y)
  let m := ((1-n.M)+n.A*c*n.y/2-(p+n.A*(n.y/2-n.k))*(1+c))/(n.A*(1+c))
  let late := fun r => r*(r+c*(r-n.y))*max n.A (n.y/(r*n.k)) ≤ 2*n.y*(n.b*r-c)
  decide (0 < n.y ∧ 0 < n.b ∧ n.b ≤ 1 ∧ 0 < n.M ∧ n.M < 1 ∧ 0 ≤ c ∧
    n.y < n.k ∧ n.k ≤ 1 ∧ 0 ≤ n.A ∧ n.A ≤ n.y/n.k^2 ∧
    0 ≤ n.H+p*(n.y-n.k)+n.A*(n.y-n.k)^2/2 ∧
    0 ≤ diff n.y ∧ 0 ≤ diff n.k ∧
    (0 < n.A → n.y < m ∧ m < n.k → 0 ≤ diff m) ∧
    (n.k < 1 → late n.k ∧ late 1))

theorem shape_sound {n : Node} (h : n.shapeOK = true) : n.Shape := by
  simp only [shapeOK,decide_eq_true_eq] at h
  obtain ⟨hy,hb,hb',hm,hm',hc,hk,hk',ha,ha',h₀,h₁,h₂,h₃,h₄⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast hy
  · exact_mod_cast hb
  · exact_mod_cast hb'
  · exact_mod_cast hm
  · exact_mod_cast hm'
  · exact_mod_cast hc
  · exact_mod_cast hk
  · exact_mod_cast hk'
  · exact_mod_cast ha
  · exact_mod_cast ha'
  · unfold Potential.quad Potential.p
    exact_mod_cast h₀
  · unfold Potential.difference Potential.p
    exact_mod_cast h₁
  · unfold Potential.difference Potential.p
    exact_mod_cast h₂
  · simp only [Potential.vertex,mem_Ioo,Potential.difference,Potential.p]
    exact_mod_cast h₃
  · unfold Potential.tailTest
    exact_mod_cast h₄

end Sharp.Windows.Strip.Exact.Node
