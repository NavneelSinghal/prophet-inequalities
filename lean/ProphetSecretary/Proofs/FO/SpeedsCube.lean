module

public import ProphetSecretary.FreeOrder
public import Mathlib.Data.ZMod.Basic

/-!
The choice of speeds in Lemma fp uses Brouwer's theorem.  Here we prove the cube
version from a finite grid argument. A cochain assigns one bit to each elementary
face, specified by its directions and its lower corner. The coboundary adds
the bits on all facets. Counting modulo two makes the orientation irrelevant.
-/

@[expose] public section
noncomputable section

namespace Sharp.FO.Cube
open Function Finset
variable {I : Type} [DecidableEq I]

private abbrev FieldFn (I : Type) := (I → ℕ) → ZMod 2
private abbrev Form (I : Type) := Finset I → FieldFn I
private def step (i : I) (x : I → ℕ) := update x i (x i + 1)
private def diff (i : I) (f : FieldFn I) : FieldFn I := fun x => f (step i x) - f x
private def d (v : Form I) : Form I := fun t => ∑ i ∈ t, diff i (v (t.erase i))

private lemma d_apply (v : Form I) (t : Finset I) (x : I → ℕ) :
    d v t x = ∑ i ∈ t, (v (t.erase i) (step i x) - v (t.erase i) x) := by
  simp [d, diff]

/-- Every codimension-two face occurs twice. -/
private lemma dd (v : Form I) (t : Finset I) : d (d v) t = 0 := by
  funext x
  simp only [d_apply, ← sum_sub_distrib, Pi.zero_apply]
  rw [sum_sigma' t (fun i => t.erase i)]
  apply sum_involution (fun p _ => ⟨p.2, p.1⟩)
  · rintro ⟨i,j⟩ h
    obtain ⟨_, hne, _⟩ := (show i ∈ t ∧ j ≠ i ∧ j ∈ t from by simpa using h)
    have hstep : step j (step i x) = step i (step j x) := by
      simp only [step, update_of_ne hne, update_of_ne hne.symm]
      exact update_comm hne.symm _ _ _
    dsimp
    rw [hstep, erase_right_comm (a := j) (b := i)]
    simp only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
    exact (show ∀ a b c e : ZMod 2, (a + b + (c + e)) + (a + c + (b + e)) = 0 from
      fun a b c e => by
        have h : ∀ z : ZMod 2, z + z = 0 := fun z => by
          simpa only [ZMod.neg_eq_self_mod_two] using add_neg_cancel z
        rw [show a + c + (b + e) = a + b + (c + e) by ac_rfl, h]) _ _ _ _
  · rintro ⟨i,j⟩ h _
    have hne := (mem_erase.mp (mem_sigma.mp h).2).1
    exact fun e => hne (congrArg Sigma.fst e)
  · intros; rfl
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hne,hj⟩ := (show i ∈ t ∧ j ≠ i ∧ j ∈ t from by simpa using h)
    exact mem_sigma.mpr ⟨hj, mem_erase.mpr ⟨hne.symm, hi⟩⟩

/-- Corners of the face with directions t and base x. -/
private def Corner (t : Finset I) (x y : I → ℕ) :=
  ∀ j, y j = x j ∨ j ∈ t ∧ y j = x j + 1

private lemma embed {t : Finset I} {x y : I → ℕ} {j : I} (hj : j ∈ t)
    {z : I → ℕ} (hz : z = step j x ∨ z = x) (hy : Corner (t.erase j) z y) :
    Corner t x y := by
  intro l
  rcases hy l with h | ⟨hl, h⟩
  · rw [h]
    rcases hz with rfl | rfl
    · by_cases e : l = j
      · subst l; exact .inr ⟨hj, update_self ..⟩
      · exact .inl (update_of_ne e ..)
    · exact .inl rfl
  · obtain ⟨hne, ht⟩ := mem_erase.mp hl
    right
    refine ⟨ht, ?_⟩
    rcases hz with rfl | rfl
    · simpa only [step, update_of_ne hne] using h
    · exact h

private def Changes (c : I → FieldFn I) (s : Finset I) (v : Form I) :=
  ∀ t x, v t x ≠ 0 → ∀ i ∈ s, ∃ y z, Corner t x y ∧ Corner t x z ∧ c i y ≠ c i z

/-- Multiply by a new bit and differentiate. If the new bit is constant
on the corners, the result vanishes because the old cochain is closed. -/
private lemma extend_changes {c : I → FieldFn I} {s : Finset I} {v : Form I}
    (h : Changes c s v) (hd : ∀ t, d v t = 0) (i : I) :
    Changes c (insert i s) (d (fun t x => c i x * v t x)) := by
  intro t x hx j hj
  rw [d_apply] at hx
  rcases mem_insert.mp hj with rfl | hjs
  · by_contra! hconst
    apply hx
    have hcx : Corner t x x := fun _ => .inl rfl
    have hh := congrFun (hd t) x
    rw [d_apply, Pi.zero_apply] at hh
    conv_rhs => rw [← mul_zero (c j x), ← hh, mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have he := hconst x (step l x) hcx (embed hl (.inl rfl) (fun _ => .inl rfl))
    rw [← he, mul_sub]
  · obtain ⟨l,hl,hl'⟩ := exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨u,hu,hu'⟩ : ∃ u, (u = step l x ∨ u = x) ∧ v (t.erase l) u ≠ 0 := by
      by_cases h0 : v (t.erase l) (step l x) = 0
      · exact ⟨x, .inr rfl, fun h1 => hl' (by simp [h0,h1])⟩
      · exact ⟨_, .inl rfl, h0⟩
    obtain ⟨y,z,hy,hz,hne⟩ := h _ _ hu' j hjs
    exact ⟨y,z,embed hl hu hy,embed hl hu hz,hne⟩

private def Grid (k : ℕ) (s : Finset I) (x : I → ℕ) :=
  ∀ i, if i ∈ s then x i < k else x i = k

/-- Sum over the s-dimensional grid, keeping the other coordinates at k.
The second clause expresses cancellation of differences with zero boundary. -/
private structure Sums (k : ℕ) (s : Finset I) (M : FieldFn I →ₗ[ZMod 2] ZMod 2) : Prop where
  agree : ∀ f g, (∀ x, Grid k s x → f x = g x) → M f = M g
  cancel : ∀ i ∈ s, ∀ f, (∀ x, x i = 0 ∨ x i = k → f x = 0) → M (diff i f) = 0

private def sumLine (k : ℕ) (i : I) : FieldFn I →ₗ[ZMod 2] FieldFn I where
  toFun f x := ∑ m ∈ range k, f (update x i m)
  map_add' f g := by ext x; simp [sum_add_distrib]
  map_smul' a f := by ext x; simp [mul_sum]

private lemma telescope (k : ℕ) (i : I) (f : FieldFn I) (x : I → ℕ) :
    sumLine k i (diff i f) x = f (update x i k) - f (update x i 0) := by
  simpa only [sumLine, LinearMap.coe_mk, AddHom.coe_mk, diff, step,
    update_self, update_idem] using sum_range_sub (fun n => f (update x i n)) k

private lemma extend_sums {k : ℕ} {s : Finset I} {M : FieldFn I →ₗ[ZMod 2] ZMod 2}
    (h : Sums k s M) (i : I) (hi : i ∉ s) :
    Sums k (insert i s) (M.comp (sumLine k i)) where
  agree f g he := by
    apply h.agree
    intro x hx
    dsimp only [sumLine, LinearMap.coe_mk, AddHom.coe_mk]
    apply sum_congr rfl
    intro m hm
    apply he
    intro j
    by_cases hji : j = i
    · subst j; simpa using mem_range.mp hm
    · simpa [hji, update_of_ne hji] using hx j
  cancel j hj f hf := by
    rw [LinearMap.comp_apply]
    rcases mem_insert.mp hj with rfl | hj'
    · have hzero : sumLine k j (diff j f) = 0 := by
        funext x
        rw [telescope, hf _ (.inr (update_self ..)), hf _ (.inl (update_self ..)), sub_self]
        rfl
      rw [hzero, map_zero]
    · have hne : j ≠ i := ne_of_mem_of_not_mem hj' hi
      have hcomm : sumLine k i (diff j f) = diff j (sumLine k i f) := by
        funext x
        simp only [sumLine, LinearMap.coe_mk, AddHom.coe_mk, diff, step,
          update_of_ne hne, update_comm hne.symm, sum_sub_distrib]
      rw [hcomm]
      apply h.cancel j hj'
      intro x hx
      dsimp only [sumLine, LinearMap.coe_mk, AddHom.coe_mk]
      apply sum_eq_zero
      exact fun m _ => hf _ (by simpa only [update_of_ne hne] using hx)

/-- Discrete intermediate value theorem in several dimensions.
Adding a direction preserves parity. All side faces cancel, the lower face
has bit zero, and the upper face gives precisely the old parity. -/
private lemma parity (k : ℕ) (c : I → FieldFn I)
    (lo : ∀ i x, x i = 0 → c i x = 0)
    (hi : ∀ i x, x i = k → c i x = 1) (s : Finset I) :
    ∃ (M : FieldFn I →ₗ[ZMod 2] ZMod 2) (v : Form I),
      Sums k s M ∧ (∀ t, d v t = 0) ∧ Changes c s v ∧ M (v s) = 1 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.proj (fun _ => k), fun _ _ => 1,
      ⟨fun f g h => h _ (fun i => by simp), by simp⟩, ?_, ?_, rfl⟩
    · intro t; funext x; simp [d_apply]
    · simp [Changes]
  | @insert i s his ih =>
    obtain ⟨M,v,hM,hd,hv,h1⟩ := ih
    let u : Form I := fun t x => c i x * v t x
    have hN := extend_sums hM i his
    refine ⟨_, d u, hN, dd u, extend_changes hv hd i, ?_⟩
    unfold d
    rw [sum_insert his, map_add, map_sum, erase_insert his]
    have hside : ∀ j ∈ s, (M.comp (sumLine k i)) (diff j (u ((insert i s).erase j))) = 0 := by
      intro j hj
      apply hN.cancel j (mem_insert_of_mem hj)
      intro x hx
      have hz : v ((insert i s).erase j) x = 0 := by
        by_contra hn
        obtain ⟨y,z,hy,hz,hne⟩ := hv _ _ hn j hj
        have ey : y j = x j := (hy j).resolve_right (by simp)
        have ez : z j = x j := (hz j).resolve_right (by simp)
        rcases hx with e | e
        · exact hne ((lo _ _ (ey.trans e)).trans (lo _ _ (ez.trans e)).symm)
        · exact hne ((hi _ _ (ey.trans e)).trans (hi _ _ (ez.trans e)).symm)
      simp [u,hz]
    rw [sum_eq_zero hside, add_zero, LinearMap.comp_apply, ← h1]
    apply hM.agree
    intro x hx
    have he : x i = k := by simpa [his] using hx i
    rw [telescope]
    dsimp [u]
    rw [hi i _ (update_self ..), lo i _ (update_self ..), zero_mul, sub_zero, one_mul,
        ← he, update_eq_self]

private lemma crossing [Fintype I] (k : ℕ) (c : I → FieldFn I)
    (lo : ∀ i x, x i = 0 → c i x = 0)
    (hi : ∀ i x, x i = k → c i x = 1) :
    ∃ x : I → ℕ, (∀ i, x i < k) ∧
      ∀ i, ∃ y z, Corner univ x y ∧ Corner univ x z ∧ c i y ≠ c i z := by
  obtain ⟨M,v,hM,_,hv,h1⟩ := parity k c lo hi univ
  have hn : ∃ x, Grid k univ x ∧ v univ x ≠ 0 := by
    by_contra! h
    have hz := hM.agree _ 0 h
    rw [map_zero, h1] at hz
    exact one_ne_zero hz
  obtain ⟨x,hx,hvx⟩ := hn
  exact ⟨x, fun i => by simpa using hx i, fun i => hv _ _ hvx i (mem_univ i)⟩

open Set

/-- Brouwer on the unit cube. Minimize the maximum displacement. If the
minimum is positive, a sufficiently fine crossing cell contradicts it. -/
theorem fixed_point [Fintype I] (f : (I → ℝ) → I → ℝ)
    (hf : ContinuousOn f (Icc 0 1)) (h : MapsTo f (Icc 0 1) (Icc 0 1)) :
    ∃ x ∈ Icc (0 : I → ℝ) 1, f x = x := by
  let D := fun x => x - f x
  have hc : ContinuousOn D (Icc 0 1) := continuousOn_id.sub hf
  obtain ⟨a,ha,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc.norm
  by_cases he : f a = a
  · exact ⟨a, ha, he⟩
  have hp : 0 < ‖D a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) _ hp
  obtain ⟨m,hmδ⟩ := exists_nat_one_div_lt hδ
  let k := m + 1
  have hk : 0 < (k : ℝ) := by unfold k; positivity
  have hkδ : 1 / (k : ℝ) < δ := by simpa [k] using hmδ
  let p := fun (x : I → ℕ) (i : I) => (x i : ℝ) / k
  have cube : ∀ x : I → ℕ, (∀ i, x i ≤ k) → p x ∈ Icc (0 : I → ℝ) 1 := by
    intro x hx
    refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) hk.le, fun i => ?_⟩
    exact (div_le_one hk).mpr (Nat.cast_le.mpr (hx i))
  let c : I → FieldFn I := fun i x =>
    if x i = 0 then 0 else if x i = k then 1 else if D (p x) i ≤ 0 then 0 else 1
  obtain ⟨x,hx,hs⟩ := crossing k c (by intros; simp [c, *])
    (by intro i x e; simp [c, e, k])
  have hx' := cube x (fun i => (hx i).le)
  suffices hh : ‖D (p x)‖ < ‖D a‖ from False.elim (hh.not_ge (hm hx'))
  apply (pi_norm_lt_iff hp).mpr
  intro i
  have bounds : ∀ y, Corner univ x y →
      |D (p x) i - D (p y) i| < ‖D a‖ ∧
      (c i y ≠ 0 → 0 ≤ D (p y) i) ∧ (c i y ≠ 1 → D (p y) i ≤ 0) := by
    intro y hy
    have hy' := cube y (fun j => by
      rcases hy j with e | ⟨_,e⟩
      · exact e.le.trans (hx j).le
      · exact e.le.trans (hx j))
    constructor
    · rw [← Real.dist_eq]
      refine (dist_le_pi_dist _ _ i).trans_lt (hu _ hx' _ hy' ?_)
      apply (dist_pi_lt_iff hδ).mpr
      intro j
      rcases hy j with e | ⟨_, e⟩
      · simpa [p,e] using hδ
      · unfold p
        rw [Real.dist_eq, ← sub_div, e, Nat.cast_add, Nat.cast_one, sub_add_cancel_left,
          abs_div, abs_neg, abs_one, abs_of_pos hk]
        exact hkδ
    · have hfy := h hy'
      have h0 : 0 ≤ f (p y) i := hfy.1 i
      have h1 : f (p y) i ≤ 1 := hfy.2 i
      by_cases e : y i = 0
      · simp [c, e, D, p, h0]
      by_cases ek : y i = k
      · have hk0 : k ≠ 0 := Nat.succ_ne_zero _
        have hp1 : p y i = 1 := by simp [p, ek, hk.ne']
        simp [c, ek, D, hp1, h1, hk0]
      simp only [c, ite_eq_right e, ite_eq_right ek]
      split
      · simp [*]
      · simp [le_of_not_ge, *]
  obtain ⟨y,z,hy,hz,hne⟩ := hs i
  obtain ⟨ey,ly,uy⟩ := bounds y hy
  obtain ⟨ez,lz,uz⟩ := bounds z hz
  rw [Real.norm_eq_abs]
  rw [abs_lt] at ey ez ⊢
  constructor
  · by_cases h0 : c i y = 0
    · linarith [lz (hne.symm.trans_eq h0)]
    · linarith [ly h0]
  · by_cases h1 : c i y = 1
    · linarith [uz (hne.symm.trans_eq h1)]
    · linarith [uy h1]

end Sharp.FO.Cube
