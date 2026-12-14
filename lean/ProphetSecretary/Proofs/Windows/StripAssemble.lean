module

public import ProphetSecretary.Proofs.Windows.StripSaved
public import ProphetSecretary.Proofs.Windows.StripRecurrence
public import ProphetSecretary.Proofs.Windows.StripKernel
public import ProphetSecretary.Proofs.Windows.DP

/-! A row is used only when the profile satisfies all the comparisons
recorded in its path. Every row still has to pass both dynamic programs.
The residual guarantee follows from the distinguished dynamic program
and the measurable rounding theorem. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped Classical
namespace Sharp.Windows.Strip
open StripDP

def Controls (a : Test) (D : Bool) (bound : ℝ) :=
  ∃ (k : ℕ) (A F : Table), k ≤ a.m ∧
    (∀ i < k, ∀ j, a.permit D i j → j = a.n) ∧
    (∀ j ≤ a.n, A a.m j = 0 ∧ F a.m j = 0) ∧
    (∀ i ∈ Finset.Icc k a.m, A i 0 = 0 ∧ F i 0 = 0) ∧
    (∀ i ∈ Finset.Ico k a.m, ∀ j, 0 < j → a.permit D i j → Down a D A F i j) ∧
    (∀ i ∈ Finset.Ico k a.m, ∀ j < a.n, Across a A F i j) ∧
    (A k a.n + accumulated a D k) / a.m ≤ bound

theorem Controls.dp {a : Test} {D : Bool} {bound : ℝ} (h : Controls a D bound)
    (ha : a.valid) : a.dp D bound := by
  obtain ⟨k,A,F,hk,hf,ht,hz,hd,hc,hi⟩ := h
  exact of_controls (A := A) (F := F) ha hk hf ht hz hd hc hi

def Expenses (a : Test) (u : Cut) (d : ℝ) :=
  a.baseCost + (∫ x in (0:ℝ)..a.star, a.p.H (u.Y x)) +
    (∫ r in (0:ℝ)..1, -log r*a.p.ℓ r) + d ≤
    if a.g = 0.72 then 0.999598300 else 0.999999115

def KernelBound (a : Test) (F : Fn) :=
  ∀ θ ∈ unit, ∀ u : Cut, u.solves (fun _ => 1) (a.p.interp F θ) a.star →
    ∀ᵐ v ∂uniform, a.p.χ v ≤ a.kernel (a.p.interp F θ) (u.Y a.star) v

structure Evidence (r : Row) (a : Test) : Prop where
  reward_eq : a.g = reward r.base
  beta_eq : a.β = coeff r.bonus
  left : a.q₀ = val r.lo
  right : a.q₁ = val r.hi
  valid : a.valid
  time : a.m = 4000
  probability : a.n = 1000
  ordinary : Controls a false 0
  distinguished : ∃ (d : ℝ) (u : Cut), Controls a true d ∧
    u.solves (fun _ => 1) a.p.L a.star ∧ Expenses a u d
  profile : ∀ {k : ℕ} (A : System k) (D : Fin k) (d q β : ℝ), A.hypotheses D d q β →
    1 < A.time 1 → r.matches A.F A.g q β →
    a.p.between a.g A.F ∧ KernelBound a A.F

variable {a : Test} {r : Row}

theorem Evidence.certified (e : Evidence r a) : a.certified := by
  obtain ⟨d,u,hd,hu,hc⟩ := e.distinguished
  have hp := hd.dp e.valid
  refine ⟨e.valid,e.time,e.probability,e.ordinary.dp e.valid,d,u,hp,hu,?_,hc⟩
  intro ρ Y q hq hr hm hy
  obtain ⟨v,hv,he⟩ := Grid.Input.bound (q := q) (D := true) (a := a) (ρ := ρ) (Y := Y)
    ⟨⟨e.valid⟩,hq,hr,hm,hy⟩
  exact he.trans (Test.dp_bound e.valid hp hv)

theorem Evidence.interval {F : Fn} {g q β : ℝ} (e : Evidence r a)
    (h : r.matches F g q β) : a.g = g ∧ a.β = β ∧ q ∈ Icc a.q₀ a.q₁ := by
  rw [e.left,e.right]
  exact ⟨e.reward_eq.trans h.1,e.beta_eq.trans h.2.1,h.2.2.1⟩

def Rows (rows : List Row) := ∀ r ∈ rows, ∃ a : Test, Evidence r a

theorem assemble {rows : List Row} (hs : Selects rows) (hr : Rows rows) :
    ∃ tests : Finset Test, (∀ a ∈ tests, a.certified) ∧
      (∀ g q β, target g q β → ∃ a ∈ tests, a.g = g ∧ a.β = β ∧ q ∈ Icc a.q₀ a.q₁) ∧
      ∀ (k : ℕ) (A : System k) (D : Fin k) (d q β : ℝ),
        A.hypotheses D d q β → 1 < A.time 1 → target A.g q β →
        ∃ a ∈ tests, a.g = A.g ∧ a.β = β ∧ a.covers q A.F := by
  let pick (r : {r // r ∈ rows}) := (hr r r.property).choose
  have ev (r : {r // r ∈ rows}) : Evidence r.val (pick r) := (hr r r.property).choose_spec
  let tests := (rows.attach.map pick).toFinset
  have mem (r : {r // r ∈ rows}) : pick r ∈ tests :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,List.mem_attach _ _,rfl⟩)
  refine ⟨tests,?_,?_,?_⟩
  · intro a ha
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact (ev r).certified
  · intro g q β h
    obtain ⟨r,hmem,hm⟩ := hs (fun _ => 0) g q β h
    exact ⟨_,mem ⟨r,hmem⟩,(ev ⟨r,hmem⟩).interval hm⟩
  · intro k A D d q β ha ht h
    obtain ⟨r,hmem,hm⟩ := hs A.F A.g q β h
    have e := ev ⟨r,hmem⟩
    obtain ⟨hg,hb,hq⟩ := e.interval hm
    exact ⟨_,mem ⟨r,hmem⟩,hg,hb,hq,e.profile A D d q β ha ht hm⟩

end Sharp.Windows.Strip
