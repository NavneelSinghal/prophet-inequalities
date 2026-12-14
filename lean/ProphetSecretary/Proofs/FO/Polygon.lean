module

public import ProphetSecretary.Proofs.FO.PolygonApproximation
public import ProphetSecretary.Proofs.FO.PolygonChord

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Polygon

/-- free-order.tex:1617, lemma partitionbound. Apply the block bound to the
mesh decomposition, then let its width go to zero and the cutoff to infinity. -/
theorem partition_bound_proved (g : Polygon) (p : LocalScore) (T' : ℝ → ℝ)
    (hT : AntitoneOn T' (Ici 0)) (hr : MapsTo T' (Ici 0) (Icc 0 1))
    (hm : (∫ x in Ioi (0:ℝ), T' x) = 1)
    (hpre : ∀ s ≥ 0, (∫ x in (0:ℝ)..s, T' x) ≤ g.F s)
    (D : ℕ → ℝ) (h0 : D 0 = 0)
    (hD : ∀ j ≤ g.m, ∀ i < j, D i + g.S p i j ≤ D j) :
    (∫ x in Ioi (0:ℝ), p.f x (T' x)) ≤ D g.m := by
  apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 (int_objective p T' hT hr hm)
    (tendsto_id : Tendsto id (atTop : Filter ℝ) atTop))
  filter_upwards [eventually_ge_atTop (g.x g.m)] with L hL
  have pos := zero_lt_one.trans_le (g.last.trans hL)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (L*lip p / ε)
  have hn' := (div_pos (mul_pos pos (lip_pos p)) hε).trans hn
  let δ := L / n
  have hd := div_pos pos hn'
  have len : L-0 = n*δ := by rw [sub_zero]; exact (mul_div_cancel₀ _ hn'.ne').symm
  obtain ⟨e,he,k,t,z,h,-,err⟩ := g.approximate p T' hT hr hm hpre hL hd n le_rfl len
  have score := mesh_bound (D := g.budget D) g.F_mono g.F_slope (g.avg_convex p)
    (g.arbitrary_block p D hD) h (by simp [g.zero])
  have d0 : g.budget D 0 = 0 := by
    simpa [g.start,h0] using g.budget_nod D (Nat.zero_le g.m)
  have a0 : g.avg p 0 t = raw p 0 t := by
    simpa [g.start] using g.avg_nod p (Nat.zero_le g.m) t
  rw [g.budget_tail D he,d0,sub_zero] at score
  rw [a0,sub_self,add_zero] at err
  apply err.trans
  apply add_le_add score
  have b : T' 0 - T' L ≤ 1 :=
    (sub_le_self _ (hr pos.le).1).trans (hr (mem_Ici.mpr le_rfl)).2
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (lip_pos p).le b) hd.le)
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hn').mpr (by linarith only [(div_lt_iff₀ hε).mp hn])

end Sharp.FO.Polygon
