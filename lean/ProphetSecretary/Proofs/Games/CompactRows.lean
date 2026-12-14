module

public import ProphetSecretary.Proofs.Games.CompactStart
public import ProphetSecretary.Proofs.Games.CompactData
public import ProphetSecretary.Proofs.Games.CountEvents
public import ProphetSecretary.Proofs.Games.Prize
import Mathlib.Order.WellQuasiOrder

/-! Construction of sorted, normalized rows for the compactness argument. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud

namespace Sharp.PS.Compact

private theorem running_lower {G : Game} {v : ℝ} (hb : G.bounded v) (hp : 1 ≤ G.P) :
    1-v ≤ G.J := by
  have := Game.sample_prob hb
  have hu : (∫ w, G.M w ∂G.sample) ≤ ∫ _ : Sample, v ∂G.sample :=
    integral_mono_ae (Game.integrable_M hb) (integrable_const _) (Game.M_le hb)
  rw [integral_const,probReal_univ,one_smul] at hu
  exact sub_le_iff_le_add.mpr (hp.trans (add_le_add le_rfl hu))

/-- If label i has a large tail, all the preceding labels contribute to
the expected count at the smaller threshold. -/
private theorem prefix_bound {k i : ℕ} {X : Family k} (h : Valid X)
    (hs : Antitone fun j : Fin k => score ((clipped X).law j))
    {δ x ε : ℝ} (hd : 0 < δ) (hdx : δ ≤ x) (hde : δ ≤ ε)
    (hi : ε < tail (clipped X) x i) :
    (i : ℝ) * (δ/2) ≤ (clipped X).count (δ/2) := by
  have hb := Clip.bounded h.2.1
  have hf : (clipped X).active.Finite := finite_Iio k
  have hia : i ∈ (clipped X).active := by
    by_contra hn
    rw [tail,ite_eq_right hn] at hi
    exact (hd.trans_le hde).not_gt hi
  have := (hb.2.2.1 i hia).1.1
  rw [tail,ite_eq_left hia] at hi
  have hscore := score_bound hd hdx (hde.trans_lt hi)
  have hil : i < k := hia
  have hsub : Finset.range i ⊆ hf.toFinset :=
    fun j hj => hf.mem_toFinset.mpr ((Finset.mem_range.mp hj).trans hil)
  rw [Late.count_eq_sum hb hf rfl (half_pos hd)]
  calc
    _ = ∑ _j ∈ Finset.range i, δ/2 := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range i, ((clipped X).law j).real (Ioi (δ/2)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have := (hb.2.2.1 j (hf.mem_toFinset.mp (hsub hj))).1.1
      have hji : (⟨j,hj'.trans hil⟩ : Fin k) ≤ ⟨i,hil⟩ := hj'.le
      exact score_tail (half_pos hd) ((half_lt_self hd).trans_le (hscore.trans (hs hji)))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => measureReal_nonneg)

private theorem tiny {m : ℕ → ℕ} (X : (n : ℕ) → Family (m n))
    (h : ∀ n, Valid (X n) ∧ prophet (X n) = 1)
    (hs : ∀ n, Antitone fun j : Fin (m n) => score ((clipped (X n)).law j))
    (hc : Bounds (fun n => clipped (X n))) :
    ∀ x > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ n, tail (clipped (X n)) x i ≤ ε := by
  intro x hx ε he
  let δ := min x ε
  have hd : 0 < δ := lt_min hx he
  obtain ⟨C,hC⟩ := hc.1 (δ/2) (half_pos hd)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (C/(δ/2)))]
    with i hi n
  exact le_of_not_gt fun hgt => ((div_lt_iff₀ (half_pos hd)).mp hi).not_ge
    ((prefix_bound (h n).1 (hs n) hd (min_le_left _ _) (min_le_right _ _) hgt).trans
      (hC (mem_range_self n)))

theorem rows (N : Option ℕ) (h : ∀ n, N = some n → approaching n) (hc : c < 1)
    (hclip : ∀ (n : ℕ) (X : Family n), (∀ i, Offer (X i)) →
      let G := clipped X
      c*G.P ≤ G.V ∧ G.V ≤ secretary X ∧ prophet X ≤ G.P ∧ G.J ≤ G.V)
    (hcounts : ∀ (n : ℕ → ℕ) (X : (k : ℕ) → Family (n k)),
      (∀ k, Valid (X k) ∧ prophet (X k) = 1) →
      Tendsto (fun k => secretary (X k)) atTop (𝓝 c) → Bounds (fun k => clipped (X k))) :
    ∃ Γ, Rows Γ N := by
  obtain ⟨m,X,hX,ht,hn⟩ := start N h
  obtain ⟨k,hk⟩ := eventually_atTop.1 (ht.eventually_lt_const hc)
  obtain ⟨φ,hφ⟩ := wellQuasiOrdered_le.exists_monotone_subseq (fun i => m (k+i))
  let p (n : ℕ) := k + φ n
  have hp : StrictMono p := fun _ _ hab => Nat.add_lt_add_left (φ.strictMono hab) _
  choose Y hv hP he _ hs using fun n => sort (X (p n)) (hX (p n)).1
  have hY (n : ℕ) : Valid (Y n) ∧ prophet (Y n) = 1 :=
    ⟨hv n,(hP n).trans (hX (p n)).2⟩
  have hy : Tendsto (fun n => secretary (Y n)) atTop (𝓝 c) :=
    (ht.comp hp.tendsto_atTop).congr' (.of_forall fun n => (he n).symm)
  have hlt (n : ℕ) : secretary (Y n) < 1 := (he n).trans_lt (hk _ (Nat.le_add_right k (φ n)))
  have hb (n : ℕ) := Clip.bounded (hv n).2.1
  have hu (n : ℕ) := (hclip _ (Y n) (hv n).2.1).2
  have hprop (n : ℕ) : 1 ≤ (clipped (Y n)).P := (hY n).2.symm.trans_le (hu n).2.1
  have hj (n : ℕ) := running_lower (hb n) (hprop n)
  have hct := hcounts (fun n => m (p n)) Y hY hy
  refine ⟨fun n => clipped (Y n),?_,fun n => finite_Iio (m (p n)),fun _ => rfl,
    fun j hj n => Iio_subset_Iio (hn j hj (p n)),?_,tiny Y hY hs hct,hprop,
    ⟨_,hy,fun n => ⟨hb n,(hu n).1,hj n,(hu n).2.2.trans (hu n).1⟩⟩,hct⟩
  · intro n
    exact ⟨Game.Prize.widen (hb n) (hlt n).le,rfl,
      (sub_pos.mpr (hlt n)).trans_le (hj n),by simp [positiveMarks,clipped]⟩
  · exact fun a b hab => Iio_subset_Iio (hφ a b hab)

end Sharp.PS.Compact
