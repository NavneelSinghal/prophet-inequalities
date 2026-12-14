module

public import ProphetSecretary.Proofs.Windows.Iteration

/-! Bounded convergence and the fixed point in win.tex:170–179. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.Windows.Length
open Percentile

variable {n : ℕ} {X : Family n} {g : ℝ} {s : ℕ → Stage X g} {d : Fin n → Fn}

lemma tendsto_B (hd : ∀ i x, Tendsto (fun k => (s k).d i x) atTop (𝓝 (d i x)))
    (i : Fin n) (v : ℝ) :
    Tendsto (fun k => (s k).sys.B i v) atTop (𝓝 ((System.mk X g d).B i v)) := by
  let Q := (System.mk X g d).Q i
  apply Tendsto.const_sub
  refine tendsto_integral_of_dominated_convergence (fun _ => max (cap g-v) 0)
    (fun k => ((s k).reg.bound.pos_int i v).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro k
    refine ae_of_all _ fun u => ?_
    simp only [pos, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ (0:ℝ))]
    exact max_le_max (sub_le_sub_right ((s k).range i (Q u)).2 v) le_rfl
  · exact ae_of_all _ fun u => ((hd i (Q u)).sub_const v).max tendsto_const_nhds

lemma tendsto_primitive (hd : ∀ i x, Tendsto (fun k => (s k).d i x) atTop (𝓝 (d i x)))
    (i : Fin n) (y : ℝ) (hy : 0 ≤ y) :
    Tendsto (fun k => primitive (s k).sys i y) atTop (𝓝 (primitive ⟨X,g,d⟩ i y)) := by
  simp only [primitive, intervalIntegral.integral_of_le hy]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun k => ((s k).reg.bound.others_cont i).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have h := (s k).reg.others_bound i hv.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg ((sub_nonneg.mpr (s k).reg.hg.2.le).trans h.1)]
    exact h.2
  · exact ae_of_all _ fun v => tendsto_finsetProd (Finset.univ.erase i)
      (fun j _ => tendsto_B hd j v)

lemma regular_limit (hX : ∀ i, Offer (X i))
    (hd : ∀ i x, Tendsto (fun k => (s k).d i x) atTop (𝓝 (d i x))) :
    Regular ⟨X,g,d⟩ := by
  have hg : g ∈ Ioo 0 1 := (s 0).reg.hg
  have mono (i : Fin n) : Monotone (d i) :=
    fun x y h => le_of_tendsto_of_tendsto (hd i x) (hd i y)
      (Eventually.of_forall fun k => (s k).mono i h)
  refine ⟨hg, ⟨fun i => (mono i).measurable.comp (Key.meas_score _ hX i), ?_⟩, ?_, ?_⟩
  · intro i u
    exact isClosed_Icc.mem_of_tendsto (hd i _) (Eventually.of_forall fun k => (s k).range i _)
  · intro i
    refine (sub_pos.mpr hg.2).trans_le (ge_of_tendsto (tendsto_B hd i 0) ?_)
    refine Eventually.of_forall fun k => (s k).reg.lower.trans ?_
    have h : Regular (s k).sys := (s k).reg
    change (s k).sys.S 0 ≤ _
    unfold System.S
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_left (h.pos i).le (h.others_bound i le_rfl).2
  · exact ge_of_tendsto (tendsto_finsetProd Finset.univ (fun j _ => tendsto_B hd j 0))
      (Eventually.of_forall fun k => (s k).reg.lower)

lemma fixed_point (hn : 0 < n) (hX : ∀ i, Offer (X i)) (hg : g ∈ Ioo 0 1) :
    ∃ d : Fin n → Fn, Regular ⟨X,g,d⟩ ∧ (∀ i x, 0 ≤ d i x) ∧
      ∀ i x, x ∈ unit → primitive ⟨X,g,d⟩ i (d i x) = g*x := by
  choose step hmono he using Stage.advance (g := g) hn hX
  let s : ℕ → Stage X g := Nat.rec (Stage.initial X g hg) (fun _ a => step a)
  let d : Fin n → Fn := fun i x => ⨆ k, (s k).d i x
  have bounded (i : Fin n) (x : ℝ) : BddAbove (range fun k => (s k).d i x) := by
    refine ⟨cap g, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact ((s k).range i x).2
  have hle (k : ℕ) (i : Fin n) (x : ℝ) : (s k).d i x ≤ d i x := le_ciSup (bounded i x) k
  have hlim (i : Fin n) (x : ℝ) : Tendsto (fun k => (s k).d i x) atTop (𝓝 (d i x)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun k => hmono (s k) i x)) (bounded i x)
  have h0 (i : Fin n) (x : ℝ) := ((s 0).range i x).1.trans (hle 0 i x)
  refine ⟨d, regular_limit hX hlim, h0, ?_⟩
  intro i x hx
  -- With a fixed upper endpoint the integrands converge by dominated
  -- convergence. The remaining interval has length tending to zero.
  have hs : Tendsto (fun k => d i x - (s (k+1)).d i x) atTop (𝓝 0) := by
    simpa using ((hlim i x).comp (tendsto_add_atTop_nat 1)).const_sub (d i x)
  have hdiff : Tendsto (fun k => primitive (s k).sys i (d i x) - g*x) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    · intro k
      have eq : primitive (s k).sys i ((s (k+1)).d i x) = g*x := by
        simpa only [clamp_eq hx] using he (s k) i x
      exact sub_nonneg.mpr (eq.ge.trans ((s k).reg.strict i |>.monotoneOn
        ((s (k+1)).range i x).1 (h0 i x) (hle (k+1) i x)))
    · intro k
      have eq : primitive (s k).sys i ((s (k+1)).d i x) = g*x := by
        simpa only [clamp_eq hx] using he (s k) i x
      change primitive (s k).sys i (d i x) - g*x ≤ _
      rw [← eq]
      exact ((s k).reg.primitive_bounds i ((s (k+1)).range i x).1 (hle (k+1) i x)).2
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((tendsto_primitive hlim i _ (h0 i x)).sub_const (g*x)) hdiff)

theorem solve (hn : 0 < n) (hX : ∀ i, Offer (X i)) (hg : g ∈ Ioo 0 1) :
    ∃ d : Fin n → Fn, (System.mk X g d).solved := by
  obtain ⟨d, hr, h0, he⟩ := fixed_point hn hX hg
  refine ⟨d, ?_, ?_⟩
  · intro i
    refine ⟨hr.inverse_continuous i _ (h0 i) (he i), ?_, ?_, hr.pos i, he i⟩
    · intro x hx y hy hxy
      apply ((hr.strict i).lt_iff_lt (h0 i x) (h0 i y)).mp
      rw [he i x hx, he i y hy]
      exact mul_lt_mul_of_pos_left hxy hg.1
    · apply (hr.strict i).injOn (h0 i 0) (show (0:ℝ) ∈ Ici 0 from le_rfl)
      rw [he i 0 ⟨le_rfl, zero_le_one⟩, mul_zero]
      simp [primitive]
  · have eq := (hr.bound.product_identity 0).trans
      (old_integrals hn hX (cap_nonneg hg) hr.bound hr.bound he)
    change 1 - (System.mk X g d).S 0 = g at eq
    change (System.mk X g d).S 0 = 1 - g
    linarith

end Sharp.Windows.Length
