module

import all ProphetSecretary.Proofs.Games.NormalUnitsFinite
public import ProphetSecretary.Proofs.Games.NormalUnitsFinite
public import ProphetSecretary.Proofs.Games.FiniteTime
public import ProphetSecretary.Prices
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Compact the surviving slots to an initial segment, shifting all old
labels to follow them. The finite flow equation identifies the stopping
values, and the product formula identifies the laws of the maxima. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Approx
open PS PS.Flow Game

variable {F G : Game} {B : ℝ}

private theorem continuation_map (hF : regular F B) (hG : regular G B)
    (hj : F.J = G.J) (hf : F.ν = 0) (hg : G.ν = 0) (f : ℕ ↪ ℕ)
    (ha : f '' F.active = G.active) (hl : ∀ i ∈ F.active, F.law i = G.law (f i))
    (S : Finset ℕ) (hS : (S : Set ℕ) ⊆ F.active) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    continuation F S s = continuation G (S.map f) s := by
  induction S using Finset.strongInductionOn generalizing s with
  | _ S ih =>
    let T := S.map f
    have hT : (T : Set ℕ) ⊆ G.active := by
      rw [← ha, Finset.coe_map]
      exact image_mono hS
    let D (t : ℝ) := continuation F S t - continuation G T t
    have hc : ContinuousOn D (Icc 0 1) :=
      (Cut.continuous_v hF.1 hF.2.1 S).sub (Cut.continuous_v hG.1 hG.2.1 T)
    apply sub_eq_zero.mp
    refine Normalize.unique (D := D) (n := S.card) (Q := fun _ => 0) hc ?_ ?_
      (by intros; simp) hs
    · intro hn
      simp only [D,T,Finset.card_eq_zero.mp hn,Finset.map_empty,Normalize.at_zero hF.2.1,
        Normalize.at_zero hG.2.1,sub_zero]
    · intro t ht
      have hd := (hasDerivAt_income hF hS (first_equation _ _ hF _ hS) ht).fun_sub
        (hasDerivAt_income hG hT (first_equation _ _ hG _ hT) ht)
      refine hd.congr_deriv ?_
      have he (j : ℕ) (h : j ∈ S) :
          (gain (F.law j) (continuation F (S.erase j) t)
            + continuation F (S.erase j) t - continuation F S t) / t =
          (gain (G.law (f j)) (continuation G (T.erase (f j)) t)
            + continuation G (T.erase (f j)) t - continuation G T t) / t - D t / t := by
        have hrec := ih _ (Finset.erase_ssubset h)
          (fun _ hl => hS (Finset.mem_of_mem_erase hl)) t (Ioo_subset_Ioc_self ht)
        rw [Finset.map_erase] at hrec
        rw [hl _ (hS h),hrec]
        unfold D T
        ring
      rw [income,income,Finset.sum_congr rfl he,Finset.sum_sub_distrib,Finset.sum_const,
        nsmul_eq_mul,hf,hg,hj]
      unfold T
      rw [Finset.sum_map]
      simp only [gain,integral_zero_measure]
      ring

private theorem V_map_pos (hF : regular F B) (hG : regular G B)
    (hj : F.J = G.J) (hf : F.ν = 0) (hg : G.ν = 0) (fin : F.active.Finite)
    (f : ℕ ↪ ℕ) (ha : f '' F.active = G.active)
    (hl : ∀ i ∈ F.active, F.law i = G.law (f i)) : F.V = G.V := by
  have he := continuation_map hF hG hj hf hg f ha hl fin.toFinset fin.coe_toFinset.subset 1
    ⟨zero_lt_one,le_rfl⟩
  simpa [continuation,v,Finset.coe_map,ha,Game.subset] using he

private theorem V_map (hF : F.bounded B) (hG : G.bounded B)
    (hb : F.bonus = 0) (hc : G.bonus = 0) (hj : F.J = G.J)
    (hf : F.ν = 0) (hg : G.ν = 0) (fin : F.active.Finite)
    (f : ℕ ↪ ℕ) (ha : f '' F.active = G.active)
    (hl : ∀ i ∈ F.active, F.law i = G.law (f i)) : F.V = G.V := by
  by_contra hn
  let ε := |F.V-G.V|/4
  have hp : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (by norm_num)
  have hj' := add_pos_of_nonneg_of_pos hF.2.1 hp
  have hrF : regular { F with J := F.J + ε } B := by
    refine ⟨bounded_J hF hj'.le,hb,hj',?_⟩
    change positiveMarks F.ν B
    simp [hf,positiveMarks]
  have hrG : regular { G with J := F.J + ε } B := by
    refine ⟨bounded_J hG hj'.le,hc,hj',?_⟩
    change positiveMarks G.ν B
    simp [hg,positiveMarks]
  have he := V_map_pos hrF hrG rfl hf hg fin f ha hl
  have h1 := V_change_J hF hj'.le
  have h2 := V_change_J hG hj'.le
  rw [he,show F.J - (F.J + ε) = -ε by ring,abs_neg,abs_of_pos hp] at h1
  rw [show G.J - (F.J + ε) = -ε by rw [← hj]; ring,abs_neg,abs_of_pos hp] at h2
  have hle := abs_sub_le F.V ({G with J := F.J + ε} : Game).V G.V
  rw [abs_sub_comm] at h2
  unfold ε at *
  linarith only [h1,h2,hle,hp]

private theorem labelCDF_prod (h : G.bounded B) (S : Finset ℕ)
    (ha : (S : Set ℕ) = G.active) (x : ℝ) :
    Slots.labelCDF G x = ∏ i ∈ S, G.law i (Iic x) := by
  have := clocks_prob h
  unfold Slots.labelCDF
  rw [tprod_eq_prod (s := S)]
  · refine Finset.prod_congr rfl ?_
    intro i hi
    have hi' : i ∈ G.active := ha ▸ Finset.mem_coe.mpr hi
    have := (h.2.2.1 i hi').1.1
    simp [Slots.below,clocks,hi',Measure.prod_prod]
  · intro i hi
    have hi' : i ∉ G.active := by rw [← ha]; exact hi
    simp [Slots.below,hi']

private theorem maximum_map (hF : F.bounded B) (hG : G.bounded B)
    (hν : F.ν = G.ν) (fin : F.active.Finite)
    (f : ℕ ↪ ℕ) (ha : f '' F.active = G.active)
    (hl : ∀ i ∈ F.active, F.law i = G.law (f i)) :
    F.sample.map F.M = G.sample.map G.M := by
  have := (Measure.isProbabilityMeasure_map_iff F.measurable_M.aemeasurable).mpr (sample_prob hF)
  apply Measure.ext_of_Iic
  intro x
  rcases le_or_gt 0 x with hx|hx
  · have hm : (fin.toFinset.map f : Set ℕ) = G.active := by
      rw [Finset.coe_map,fin.coe_toFinset,ha]
    rw [Slots.maximum_Iic hF hx,Slots.maximum_Iic hG hx,hν,labelCDF_prod hF _ fin.coe_toFinset,
      labelCDF_prod hG _ hm,Finset.prod_map]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [hl _ (fin.mem_toFinset.mp hi)]
  · rw [Slots.maximum_Iic_neg _ hx,Slots.maximum_Iic_neg _ hx]

private theorem prefix_embedding {n : ℕ} (P : Finset (Fin n)) :
    ∃ f : ℕ ↪ ℕ, (∀ j, f (P.card + j) = n + j) ∧
      (∀ i, i < P.card → ∃ j ∈ P, f i = j.val) ∧
      (∀ j ∈ P, ∃ i < P.card, f i = j.val) := by
  let e := P.equivFin.symm
  let f (i : ℕ) := if hi : i < P.card then (e ⟨i,hi⟩).val.val else n + (i-P.card)
  have hinj : Function.Injective f := by
    intro i j h
    unfold f at h
    split_ifs at h with hi hj hj
    · exact congrArg Fin.val (e.injective (Subtype.ext (Fin.ext h)))
    · have hlt := (e ⟨i,hi⟩).val.isLt
      omega
    · have hlt := (e ⟨j,hj⟩).val.isLt
      omega
    · omega
  refine ⟨⟨f,hinj⟩,fun j => ?_,fun i hi => ?_,fun j hj => ?_⟩
  · change f _ = _
    simp [f]
  · exact ⟨_,(e ⟨i,hi⟩).property,dite_eq_left hi⟩
  · obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
    refine ⟨i.val,i.isLt,?_⟩
    change f _ = _
    simp [f,i.isLt,hi]

theorem relabel {G : Game} {ν : Law} {B : ℝ} (h : G.bounded B) (hf : G.active.Finite)
    (hb : G.bonus = 0) (h0 : G.ν = 0) (hv : positiveMarks ν B) (n : ℕ) (hn : 1 ≤ n)
    (s : ℝ) (hs : s ∈ Ioc 0 1) (w : Sample) :
    let L := G.slots n n ν
    let t : Fin n → ℝ := fun i => (w.1 i).1
    let z : Sample := (fun k => w.1 (n+k),w.2)
    let A := L.subset (L.pending w (1-s)) s
    let H := G.subset (G.pending z (1-s)) s
    let D := H.slots n (Game.clockCount n s t) ν
    A.V = D.V ∧ A.sample.map A.M = D.sample.map D.M := by
  intro L t z A H D
  let P := Finset.univ.filter fun i => 1-s < t i
  obtain ⟨f,htail,hpre,hsurj⟩ := prefix_embedding P
  have ha (j : ℕ) : n+j ∈ A.active ↔ j ∈ H.active := by
    simp only [A,H,Game.subset,mem_inter_iff,Game.pending,mem_ofPred_eq,L,slots_active,z]
  have hslot (j : Fin n) : j.val ∈ A.active ↔ j ∈ P := by
    have hj : j.val ∈ L.active := (G.slots_prefix ν n n j.isLt).1
    simp [A,Game.subset,Game.pending,hj,P,t]
  have he : f '' D.active = A.active := by
    ext k
    constructor
    · rintro ⟨i,hi,rfl⟩
      change i ∈ Iio P.card ∪ (fun j => P.card+j) '' H.active at hi
      rcases hi with hi|⟨j,hj,rfl⟩
      · obtain ⟨j,hj,hij⟩ := hpre i hi
        rw [hij,hslot]
        exact hj
      · rw [htail,ha]
        exact hj
    · intro hk
      rcases lt_or_ge k n with hkn|hkn
      · obtain ⟨i,hi,hik⟩ := hsurj ⟨k,hkn⟩ ((hslot ⟨k,hkn⟩).mp hk)
        exact ⟨i,Or.inl hi,hik⟩
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hkn
        exact ⟨P.card + j,Or.inr ⟨j,(ha j).mp hk,rfl⟩,htail j⟩
  have hl (i : ℕ) (hi : i ∈ D.active) : D.law i = A.law (f i) := by
    change (H.slots n P.card ν).law i = (G.slots n n ν).law (f i)
    change i ∈ Iio P.card ∪ (fun j => P.card+j) '' H.active at hi
    rcases hi with hi|⟨j,hj,rfl⟩
    · obtain ⟨j,_,hij⟩ := hpre i hi
      rw [hij,(G.slots_prefix ν n n j.isLt).2,(H.slots_prefix ν n P.card hi).2]
    · rw [htail,slots_law,slots_law]
      rfl
  have fin : D.active.Finite :=
    (finite_Iio P.card).union ((hf.inter_of_left _).image (fun j => P.card+j))
  have hA : A.bounded B := bounded_subset (bounded_slots h hv hn n) _ (Ioc_subset_Icc_self hs)
  have hD : D.bounded B := bounded_slots (bounded_subset h _ (Ioc_subset_Icc_self hs)) hv hn _
  have hz : D.ν = 0 := by change ENNReal.ofReal s • G.ν = 0; rw [h0,smul_zero]
  exact ⟨(V_map hD hA hb hb rfl hz hz fin f he hl).symm,
    (maximum_map hD hA rfl fin f he hl).symm⟩

end Sharp.Prices.Approx
