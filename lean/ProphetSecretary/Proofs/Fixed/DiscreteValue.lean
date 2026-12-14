module

public import ProphetSecretary.Proofs.Fixed.DiscreteData
public import ProphetSecretary.Proofs.Games.FloorDummyValue
import all ProphetSecretary.Proofs.Prices.ApproxRelabel
import Mathlib.Tactic.Linarith

/-! A label with zero probability of a positive mark can be omitted
without changing either value. The remaining labels keep their laws
when the distinguished clock is moved to index zero. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Fixed.Discrete
open Game PS Prices
variable {E : Normal} {x B : ℝ} {i n : ℕ} {G F : Game}

private theorem dummy (h : G.bounded B) (hi : i ∈ G.active)
    (hz : ¬0 < Prices.success G i) : G.law i = Measure.dirac 0 := by
  have ho := (h.2.2.1 i hi).1
  have := ho.1
  have he : (G.law i).real (Ioi 0) = 0 := le_antisymm (not_lt.mp hz) measureReal_nonneg
  have ha : ∀ᵐ x ∂G.law i, x ≤ 0 := by
    rw [ae_iff]
    simpa [not_le,Ioi] using (measureReal_eq_zero_iff (measure_ne_top (G.law i) (Ioi 0))).mp he
  have hid : id =ᵐ[G.law i] fun _ => (0:ℝ) := by
    filter_upwards [ho.2.1,ha] with x hp hn
    exact le_antisymm hn hp
  simpa [Measure.map_const] using Measure.map_congr hid

private theorem omitV (h : G.bounded B) (hf : G.active.Finite)
    (hb : G.bonus = 0) (hj : 0 < G.J) {S : Set ℕ} (hS : S ⊆ G.active)
    (hz : ∀ i ∈ G.active, i ∉ S → G.law i = Measure.dirac 0) :
    G.V = {G with active := S}.V := by
  have aux (T : Finset ℕ) (hT : (T : Set ℕ) ⊆ G.active \ S) :
      G.V = {G with active := G.active \ (T : Set ℕ)}.V := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T _ ih =>
      have h₀ := hT (Finset.mem_insert_self j T)
      have hd : (T : Set ℕ) ⊆ G.active \ S := fun _ h' => hT (Finset.mem_insert_of_mem h')
      let A : Game := {G with active := G.active \ (T : Set ℕ)}
      have ha : A.bounded B := bounded_active_subset h sdiff_subset
      have he : (A.without (j+1)).active = G.active \ ((insert j T : Finset ℕ) : Set ℕ) := by
        ext k
        simp [A,without,and_assoc,and_comm]
      rw [ih hd]
      refine (Floor.Dummy.V_eq (i := j) ha hb hj (hz j h₀.1 h₀.2)).trans ?_
      exact Trial.equivalent_V he rfl rfl rfl fun _ _ => rfl
  have hh := aux (hf.sdiff (t := S)).toFinset (hf.sdiff.coe_toFinset.subset)
  simpa [sdiff_sdiff_eq_self hS] using hh

private theorem omitM (h : G.bounded B) (hf : G.active.Finite)
    {S : Set ℕ} (hS : S ⊆ G.active)
    (hz : ∀ i ∈ G.active, i ∉ S → G.law i = Measure.dirac 0) :
    let A := {G with active := S}
    G.sample.map G.M = A.sample.map A.M := by
  let A := {G with active := S}
  have := (Measure.isProbabilityMeasure_map_iff G.measurable_M.aemeasurable).mpr (sample_prob h)
  have ha : A.bounded B := bounded_active_subset h hS
  have hs := hf.subset hS
  apply Measure.ext_of_Iic
  intro x
  rcases le_or_gt 0 x with hx|hx
  · rw [Slots.maximum_Iic h hx,Slots.maximum_Iic ha hx,
      Approx.labelCDF_prod h _ hf.coe_toFinset,Approx.labelCDF_prod ha _ hs.coe_toFinset]
    have hh : hs.toFinset ⊆ hf.toFinset := fun _ hi =>
      hf.mem_toFinset.mpr (hS (hs.mem_toFinset.mp hi))
    have he : (∏ i ∈ hs.toFinset, G.law i (Iic x)) = ∏ i ∈ hf.toFinset, G.law i (Iic x) := by
      apply Finset.prod_subset hh
      intro i hi hn
      rw [hz i (hf.mem_toFinset.mp hi) (mt hs.mem_toFinset.mpr hn)]
      simp [hx]
    rw [← he]
  · rw [Slots.maximum_Iic_neg _ hx,Slots.maximum_Iic_neg _ hx]

private theorem drop_rename (h : G.bounded B) (hf : G.active.Finite) (hb : G.bonus = 0)
    (hj : 0 < G.J) (hν : G.ν = 0) {S : Set ℕ} (hS : S ⊆ G.active)
    (hz : ∀ i ∈ G.active, i ∉ S → G.law i = Measure.dirac 0)
    (hF : F.bounded B) (hb' : F.bonus = 0) (hj' : G.J = F.J) (hν' : F.ν = 0)
    (f : ℕ ↪ ℕ) (ha : f '' S = F.active) (hl : ∀ i ∈ S, G.law i = F.law (f i)) :
    F.V = G.V ∧ F.sample.map F.M = G.sample.map G.M := by
  let A := {G with active := S}
  have hu : A.bounded B := bounded_active_subset h hS
  refine ⟨?_,?_⟩
  · exact ((omitV h hf hb hj hS hz).trans (Approx.V_map hu hF hb hb' hj' hν hν'
      (hf.subset hS) f ha hl)).symm
  · exact ((omitM h hf hS hz).trans (Approx.maximum_map hu hF (hν.trans hν'.symm)
      (hf.subset hS) f ha hl)).symm


private def shift (n : ℕ) : ℕ ↪ ℕ where
  toFun i := if i = Window.principal n then 0 else i+1
  inj' := by
    intro i j h
    dsimp only at h
    split_ifs at h <;> omega

private theorem shift_main (n : ℕ) : shift n (Window.principal n) = 0 := ite_eq_left rfl

private theorem shift_old (hi : i ∈ (approx E n).active) : shift n i = i+1 :=
  ite_eq_right (ne_of_mem_of_not_mem hi (Window.fresh E n))

private theorem full_value (h : E.valid) (hn : 1 ≤ n) (hb : (row E n).G.bounded E.G.V) :
    (row E n).G.V = (Window.full E n).V ∧ (row E n).G.P = (Window.full E n).P := by
  let S := insert (Window.principal n) (retain (approx E n)).active
  have hs : S ⊆ (Window.full E n).active := insert_subset_insert (fun _ hi => hi.1)
  have he : shift n '' S = (row E n).G.active := by
    rw [show S = _ from rfl,image_insert_eq,shift_main]
    apply congrArg (insert 0)
    exact image_congr (fun _ hi => shift_old hi.1)
  have hz : ∀ i ∈ (Window.full E n).active, i ∉ S → (Window.full E n).law i = Measure.dirac 0 := by
    rintro i (rfl|hi) hnS
    · exact (hnS (Or.inl rfl)).elim
    rw [Window.other_law hi]
    exact dummy (Approx.approx_bound h hn) hi (fun hh => hnS (Or.inr ⟨hi,hh⟩))
  have hl : ∀ i ∈ S, (Window.full E n).law i = (row E n).G.law (shift n i) := by
    rintro i (rfl|hi)
    · rw [shift_main,Window.main_law]; rfl
    · rw [shift_old hi.1,Window.other_law hi.1,row_law]
  obtain ⟨hv,hm⟩ := drop_rename (Window.full_bound h hn) (Window.finite E n) h.1.1.2.1
    (show 0 < E.G.J from zero_lt_one.trans_eq h.2.1.symm) rfl hs hz hb h.1.1.2.1 rfl rfl
    (shift n) he hl
  refine ⟨hv,?_⟩
  have hm' (G : Game) : (∫ y, y ∂G.sample.map G.M) = ∫ w, G.M w ∂G.sample :=
    integral_map G.measurable_M.aemeasurable measurable_id.aestronglyMeasurable
  rw [P,P,← hm',← hm',hm]
  rfl

private theorem ordinary_value (h : E.valid) (hn : 1 ≤ n) (hb : (row E n).G.bounded E.G.V) :
    (row E n).ordinary.V = (approx E n).V ∧
    (row E n).ordinary.sample.map (row E n).O = (approx E n).sample.map (approx E n).M := by
  let f : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩
  let S := (retain (approx E n)).active
  have hs : S ⊆ (approx E n).active := fun _ hi => hi.1
  have he : f '' S = (row E n).ordinary.active := by
    ext i
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨Or.inr ⟨j,hj,rfl⟩,by change j+1+1 ≠ 1; omega⟩
    · rintro ⟨(rfl|hi),hne⟩
      · exact absurd rfl hne
      · exact hi
  have hg := Approx.approx_bound h hn
  exact drop_rename hg (Window.finite_approx E n) h.1.1.2.1
    (show 0 < E.G.J from zero_lt_one.trans_eq h.2.1.symm) rfl hs
    (fun _ hi hnS => dummy hg hi fun hh => hnS ⟨hi,hh⟩)
    (bounded_without hb 1) h.1.1.2.1 rfl rfl f he (fun _ _ => rfl)


theorem row_value (h : E.valid) (hn : 1 ≤ n) :
    (row E n).G.V ≤ (Window.full E n).V ∧ (row E n).G.P = (Window.full E n).P ∧
    (row E n).ordinary.V = (approx E n).V ∧
    (row E n).ordinary.sample.map (row E n).O = (approx E n).sample.map (approx E n).M := by
  have hb := row_bound h hn
  obtain ⟨hv,hp⟩ := full_value h hn hb
  exact ⟨hv.le,hp,ordinary_value h hn hb⟩

end Sharp.Fixed.Discrete
