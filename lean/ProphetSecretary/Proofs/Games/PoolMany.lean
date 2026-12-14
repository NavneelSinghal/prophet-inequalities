module

public import ProphetSecretary.Proofs.Games.PoolOne

/-! Pool all labels at and above a cutoff in a finite game. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical Sharp.Cloud
namespace Sharp.PS.Pool
open Game Flow

def pooled (G : Game) (k : ℕ) : Game :=
  {G with
    active := G.active ∩ Iio k,
    ν := G.ν + Measure.sum (fun i : ℕ =>
      if i ∈ G.active ∧ k ≤ i then (G.law i).restrict (Ioi 0) else 0)}

variable {G : Game} {i : ℕ} {B : ℝ}

private theorem one_full (h : regular G B) (hf : G.active.Finite) (hi : i ∈ G.active) :
    regular (poolOne G i) B ∧ (poolOne G i).V ≤ G.V := by
  obtain ⟨ho,hu⟩ := h.1.2.2.1 i hi
  have := ho.1
  have hp : positiveMarks ((G.law i).restrict (Ioi 0)) B :=
    ⟨measure_lt_top _ _,(ae_restrict_mem measurableSet_Ioi).and (ae_restrict_of_ae hu)⟩
  have hr : regular (poolOne G i) B :=
    ⟨bounded_addStream (bounded_without h.1 _) hp,h.2.1,h.2.2.1,
      ⟨by rw [poolOne,addStream,without,add_apply]; exact ENNReal.add_lt_top.mpr ⟨h.2.2.2.1,hp.1⟩,
        ae_add_measure_iff.mpr ⟨h.2.2.2.2,hp.2⟩⟩⟩
  have ha : (poolOne G i).active.Finite := hf.subset (fun _ hj => hj.1)
  let S := ha.toFinset
  have hs : (S : Set ℕ) = (poolOne G i).active := ha.coe_toFinset
  have ht : ((insert i S : Finset ℕ) : Set ℕ) = G.active := by
    rw [Finset.coe_insert,hs]
    ext j
    simp [poolOne,addStream,without]
    by_cases hj : j = i
    · simp [hj,hi]
    · simp [hj]
  refine ⟨hr,?_⟩
  have hv := one h hr hi S hs.subset 1 ⟨zero_lt_one,le_rfl⟩
  simpa only [sub_self,zero_mul,zero_add,one_mul,continuation,v,Game.subset,hs,ht,
    inter_self,ENNReal.ofReal_one,one_smul] using hv

private def group (G : Game) (S : Finset ℕ) : Game :=
  {G with
    active := G.active \ (S : Set ℕ),
    ν := G.ν + ∑ j ∈ S, (G.law j).restrict (Ioi 0)}

private theorem group_insert (G : Game) {S : Finset ℕ} (hi : i ∉ S) :
    group G (insert i S) = poolOne (group G S) i := by
  have ha : G.active \ ((insert i S : Finset ℕ) : Set ℕ) =
      {j ∈ G.active \ (S : Set ℕ) | j+1 ≠ i+1} := by
    ext j
    simp [and_assoc,and_comm]
  simp only [poolOne,group,addStream,without,ha,Finset.sum_insert hi,add_assoc,
    add_comm ((G.law i).restrict (Ioi 0))]

private theorem group_le (h : regular G B) (hf : G.active.Finite)
    (S : Finset ℕ) (hS : (S : Set ℕ) ⊆ G.active) :
    regular (group G S) B ∧ (group G S).V ≤ G.V := by
  induction S using Finset.induction_on with
  | empty => simpa [group] using And.intro h (le_refl G.V)
  | @insert i S hi ih =>
    rw [Finset.coe_insert] at hS
    obtain ⟨hg,hv⟩ := ih (fun _ hj => hS (Or.inr hj))
    have ha : (group G S).active.Finite := hf.subset (fun _ hj => hj.1)
    have hi' : i ∈ (group G S).active := ⟨hS (Or.inl rfl),hi⟩
    rw [group_insert G hi]
    obtain ⟨hr,hl⟩ := one_full hg ha hi'
    exact ⟨hr,hl.trans hv⟩

theorem many (h : regular G B) (hf : G.active.Finite) (k : ℕ) :
    regular (pooled G k) B ∧ (pooled G k).V ≤ G.V := by
  let S := (hf.inter_of_left (Ici k)).toFinset
  have hs (i : ℕ) : i ∈ S ↔ i ∈ G.active ∧ k ≤ i := by simp [S]
  have ha : G.active \ (S : Set ℕ) = G.active ∩ Iio k := by
    ext i
    simp only [mem_sdiff,Finset.mem_coe,hs,mem_inter_iff,mem_Iio]
    by_cases hi : i ∈ G.active <;> simp [hi]
  have he : Measure.sum (fun i : ℕ =>
      if i ∈ G.active ∧ k ≤ i then (G.law i).restrict (Ioi 0) else 0) =
      ∑ i ∈ S, (G.law i).restrict (Ioi 0) := by
    ext A hA
    rw [Measure.sum_apply _ hA,sum_apply,tsum_eq_sum (s:=S)]
    · exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left ((hs i).mp hi)]
    · intro i hi
      simp only [ite_eq_right (mt (hs i).mpr hi),FunLike.coe_zero,Pi.zero_apply]
  have hg : pooled G k = group G S := by simp only [pooled,group,ha,he]
  rw [hg]
  exact group_le h hf S (fun i hi => ((hs i).mp hi).1)

end Sharp.PS.Pool
