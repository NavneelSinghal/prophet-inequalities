module

public import ProphetSecretary.Proofs.FO.DistinguishedCells

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Large.Constants
open Big

def den (d v : ℕ) := 3*(scale-d+2*v)
lemma den_pos {d : ℕ} (h : d < scale) (v : ℕ) : 0 < den d v :=
  Nat.mul_pos (by decide) (Nat.add_pos_left (Nat.sub_pos_of_lt h) _)

lemma Mcell_exact {d : ℕ} (h : d < scale) (v : ℕ) (l r : Node) :
    ((r.x-l.x:ℕ) : ℝ)/scale * momentFn (d/(scale:ℝ)) (v/(scale:ℝ)) (l.y/(scale:ℝ)) =
      (Mcell d v l r : ℝ)/(den d v : ℝ)/one := by
  have s := spos
  have dh : 0 < (scale:ℝ)-d := sub_pos.mpr (by exact_mod_cast h)
  have pd : 0 < (scale:ℝ)-d+2*v := by positivity
  have e : 1-(d:ℝ)/scale+2*(v/(scale:ℝ)) = ((scale:ℝ)-d+2*v)/scale := by field_simp
  rw [momentFn,e,Mcell,den,one_eq]
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h.le]
  field_simp

variable {N : ℕ → Node} {B c m d v : ℕ} {g : Polygon}

lemma moment_ceiling (hd : d < scale) (N : ℕ → Node) (m v : ℕ) :
    (∑ i ∈ Finset.range m, (Mcell d v (N i) (N (i+1)) : ℝ)/(den d v : ℝ)/one) ≤
      (integral N m d v : ℝ)/one := by
  rw [← Finset.sum_div,← Finset.sum_div,← sumCells_eq]
  apply div_le_div_of_nonneg_right _ one_pos.le
  exact (div_le_iff₀ (show (0:ℝ) < den d v from by exact_mod_cast den_pos hd v)).mpr
    (ceil_lower _ _ (den_pos hd v))

lemma base_eq (hc : c ≤ scale) :
    (base c : ℝ)/one = 1 - c/(scale:ℝ)*(A/(scale:ℝ)) := by
  rw [base,Nat.cast_mul,base_cast hc,Nat.cast_pow,one_eq]
  have := spos
  field_simp

lemma tau_lower (hx : ∀ i ≤ g.m, g.x i = (N i).x/(scale:ℝ))
    (h : cellsCheck N B g.m = true) (hc : 0 < c) (hc' : c ≤ scale)
    (hd : d < scale) (hi : integral N g.m d v ≤ base c) :
    (tauLower N g.m d v c : ℝ)/one ≤
      tau (stepScore g N B c h hc hc').score (d/(scale:ℝ)) (v/(scale:ℝ)) := by
  let s := stepScore g N B c h hc hc'
  rw [s.tau_eq,tauLower,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_ofNat,
    mul_div_assoc,sub_div,base_eq hc']
  have eq :
      (∑ i ∈ Finset.range g.m, g.width i (i+1)*momentFn (d/(scale:ℝ)) (v/(scale:ℝ)) (s.y i)) =
      ∑ i ∈ Finset.range g.m, (Mcell d v (N i) (N (i+1)) : ℝ)/(den d v : ℝ)/one := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [width_cast hx (Finset.mem_range.mp hi)]
    exact Mcell_exact hd v (N i) (N (i+1))
  rw [eq]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (moment_ceiling hd N g.m v) _) (by norm_num)

lemma tau_floor {t : ℝ} (L v : ℕ) (ht : (L:ℝ)/one ≤ t) :
    ((L*v/scale : ℕ) : ℝ)/one ≤ t*(v/(scale:ℝ)) := by
  have s := spos
  have h : ((L*v/scale:ℕ):ℝ)*scale ≤ L*(v:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (L*v) scale
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ v/(scale:ℝ)))
  refine (div_le_div_of_nonneg_right ((le_div_iff₀ s).mpr h) one_pos.le).trans (le_of_eq ?_)
  have := one_pos
  field_simp

end Sharp.FO.Large.Constants
