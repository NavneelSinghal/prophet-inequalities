module

public import ProphetSecretary.Proofs.FO.PolygonScore

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Polygon

def mix (u a b : ℝ) : ℝ := (1-u)*a + u*b

@[simp] lemma mix_zero (a b : ℝ) : mix 0 a b = a := by simp [mix]
@[simp] lemma mix_one (a b : ℝ) : mix 1 a b = b := by simp [mix]

lemma mix_mono {u v a b : ℝ} (h : u ≤ v) (hab : a ≤ b) :
    mix u a b ≤ mix v a b := by
  unfold mix
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hab)]

lemma mix_mem {u a b : ℝ} (h : u ∈ unitI) (hab : a ≤ b) : mix u a b ∈ Icc a b :=
  ⟨by simpa using mix_mono h.1 hab, by simpa using mix_mono h.2 hab⟩

lemma mix_le {u a b c d : ℝ} (hu : u ∈ unitI) (h : a ≤ c) (h' : b ≤ d) :
    mix u a b ≤ mix u c d :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left h' hu.1)

lemma mix_const_le {u a b c : ℝ} (hu : u ∈ unitI) (h : c ≤ a) (h' : c ≤ b) :
    c ≤ mix u a b := by
  have := mix_le hu h h'
  rwa [show mix u c c = c by unfold mix; ring] at this

lemma exists_mix {a x b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ u ∈ unitI, x = mix u a b := by
  rcases (ha.trans hb).eq_or_lt with rfl|h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [ha.antisymm hb]⟩
  refine ⟨(x-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h.le),
    (div_le_one (sub_pos.mpr h)).mpr (by linarith)⟩, ?_⟩
  have := sub_pos.mpr h
  unfold mix
  field_simp
  ring

variable (g : Polygon)

lemma nod_lt {i j : ℕ} (hj : j ≤ g.m) (h : i < j) : g.x i < g.x j :=
  g.inc (h.le.trans hj) hj h

lemma nod_le {i j : ℕ} (hj : j ≤ g.m) (h : i ≤ j) : g.x i ≤ g.x j :=
  g.inc.monotoneOn (h.trans hj) hj h

lemma nod_nonneg {i : ℕ} (hi : i ≤ g.m) : 0 ≤ g.x i := by
  simpa only [g.start] using g.nod_le hi (Nat.zero_le i)

lemma m_pos : 0 < g.m := by
  by_contra! h
  have := g.last
  rw [Nat.eq_zero_of_le_zero h, g.start] at this
  norm_num at this

def pt (i : ℕ) (u : ℝ) := mix u (g.x i) (g.x (i+1))

lemma pt_mem {i : ℕ} (hi : i < g.m) {u : ℝ} (hu : u ∈ unitI) :
    g.pt i u ∈ Icc (g.x i) (g.x (i+1)) :=
  mix_mem hu (g.nod_le hi (Nat.le_succ _))

lemma pt_mono {i : ℕ} (hi : i < g.m) {u v : ℝ} (h : g.pt i u ≤ g.pt i v) : u ≤ v := by
  unfold pt mix at h
  by_contra! hh
  have h' := g.nod_lt hi (Nat.lt_succ_self _)
  nlinarith only [h, mul_pos (sub_pos.mpr hh) (sub_pos.mpr h')]

lemma cell_exists {s : ℝ} (hs : 0 ≤ s) (h : s ≤ g.x g.m) :
    ∃ i < g.m, ∃ u ∈ unitI, s = g.pt i u := by
  suffices ∀ n : ℕ, 0 < n → s ≤ g.x n → ∃ i < n, ∃ u ∈ unitI, s = g.pt i u from
    this g.m g.m_pos h
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro _ hh
    by_cases hn : g.x n ≤ s
    · exact ⟨n, Nat.lt_succ_self _, exists_mix hn hh⟩
    have pos : 0 < n := Nat.pos_of_ne_zero (fun e => hn (by rw [e,g.start]; exact hs))
    obtain ⟨i,hi,hu⟩ := ih pos (le_of_not_ge hn)
    exact ⟨i,hi.trans (Nat.lt_succ_self _),hu⟩

/-- Linear interpolation on the polygon, with the value W in the tail. -/
def extVal (V : ℕ → ℝ) (W : ℝ → ℝ) (s : ℝ) :=
  if h : ∃ i < g.m, ∃ u ∈ unitI, s = g.pt i u then
    mix h.choose_spec.2.choose (V h.choose) (V (h.choose+1))
  else W s

lemma pt_unique {i : ℕ} (hi : i < g.m) {u v : ℝ}
    (h : g.pt i u = g.pt i v) : u = v :=
  (g.pt_mono hi h.le).antisymm (g.pt_mono hi h.ge)

@[simp] lemma pt_zero (i : ℕ) : g.pt i 0 = g.x i := mix_zero _ _
@[simp] lemma pt_one (i : ℕ) : g.pt i 1 = g.x (i+1) := mix_one _ _

lemma mix_congr (V : ℕ → ℝ) {i j : ℕ} (hi : i < g.m) (hj : j < g.m)
    {u v : ℝ} (hu : u ∈ unitI) (hv : v ∈ unitI) (h : g.pt i u = g.pt j v) :
    mix u (V i) (V (i+1)) = mix v (V j) (V (j+1)) := by
  wlog hij : i ≤ j generalizing i j u v
  · exact (this hj hi hv hu h.symm (le_of_not_ge hij)).symm
  rcases hij.eq_or_lt with rfl|hij
  · rw [g.pt_unique hi h]
  have h1 := (g.pt_mem hi hu).2
  have h2 := (g.pt_mem hj hv).1
  have h3 := g.nod_le hj.le hij
  have h4 : i+1 = j := by
    by_contra hh
    have := g.nod_lt hj.le (lt_of_le_of_ne hij hh)
    linarith
  have hu' : u = 1 := g.pt_unique hi (by rw [pt_one]; linarith)
  have hv' : v = 0 := g.pt_unique hj (by rw [pt_zero]; linarith)
  simp [hu',hv',h4]

lemma ext_pt (V : ℕ → ℝ) (W : ℝ → ℝ) {i : ℕ} (hi : i < g.m)
    {u : ℝ} (hu : u ∈ unitI) : g.extVal V W (g.pt i u) = mix u (V i) (V (i+1)) := by
  have e : ∃ j < g.m, ∃ v ∈ unitI, g.pt i u = g.pt j v := ⟨i,hi,u,hu,rfl⟩
  rw [extVal, dite_eq_left e]
  exact g.mix_congr V e.choose_spec.1 hi e.choose_spec.2.choose_spec.1 hu
    e.choose_spec.2.choose_spec.2.symm

lemma ext_nod (V : ℕ → ℝ) (W : ℝ → ℝ) {i : ℕ} (hi : i ≤ g.m) :
    g.extVal V W (g.x i) = V i := by
  rcases hi.eq_or_lt with he|hl
  · have h : i-1 < g.m := by have := g.m_pos; omega
    simpa [show i-1+1 = i by omega] using
      g.ext_pt V W h (show (1:ℝ) ∈ unitI from ⟨zero_le_one,le_rfl⟩)
  · simpa using g.ext_pt V W hl (show (0:ℝ) ∈ unitI from ⟨le_rfl,zero_le_one⟩)

lemma ext_tail (V : ℕ → ℝ) (W : ℝ → ℝ) (hw : V g.m = W (g.x g.m))
    {s : ℝ} (hs : g.x g.m ≤ s) : g.extVal V W s = W s := by
  rcases hs.eq_or_lt with rfl|hs
  · exact (g.ext_nod V W le_rfl).trans hw
  unfold extVal
  split
  · next h =>
      obtain ⟨i,hi,u,hu,rfl⟩ := h
      exact False.elim (hs.not_ge ((g.pt_mem hi hu).2.trans (g.nod_le le_rfl hi)))
  · rfl

lemma mono_of_cells (f : ℝ → ℝ)
    (aff : ∀ i < g.m, ∀ u ∈ unitI, f (g.pt i u) = mix u (f (g.x i)) (f (g.x (i+1))))
    (step : ∀ i < g.m, f (g.x i) ≤ f (g.x (i+1)))
    (tail : MonotoneOn f (Ici (g.x g.m))) : MonotoneOn f (Ici 0) := by
  have nod : ∀ i j : ℕ, j ≤ g.m → i ≤ j → f (g.x i) ≤ f (g.x j) := by
    intro i j hj h
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (step _ hj)
  intro x hx y hy hxy
  rcases le_total (g.x g.m) x with h|h
  · exact tail h (h.trans hxy) hxy
  obtain ⟨i,hi,u,hu,rfl⟩ := g.cell_exists hx h
  rw [aff _ hi _ hu]
  rcases le_total (g.x g.m) y with h'|h'
  · exact (mix_mem hu (step _ hi)).2.trans
      ((nod _ _ le_rfl hi).trans (tail (mem_Ici.mpr le_rfl) h' h'))
  obtain ⟨j,hj,v,hv,rfl⟩ := g.cell_exists hy h'
  rw [aff _ hj _ hv]
  rcases lt_trichotomy i j with hij|rfl|hij
  · exact (mix_mem hu (step _ hi)).2.trans
      ((nod _ _ hj.le hij).trans (mix_mem hv (step _ hj)).1)
  · exact mix_mono (g.pt_mono hi hxy) (step _ hi)
  · have hh := (g.pt_mem hj hv).2.trans ((g.nod_le hi.le hij).trans (g.pt_mem hi hu).1)
    rw [← aff _ hi _ hu, ← aff _ hj _ hv, hxy.antisymm hh]

lemma F_mono : MonotoneOn g.F (Ici 0) := by
  refine g.mono_of_cells _ g.affine (fun i hi => sub_nonneg.mp (g.slopes i hi).1) ?_
  intro x hx y hy _
  rw [g.flat _ hx, g.flat _ hy]

lemma F_slope (s x : ℝ) (hs : 0 ≤ s) (h : s ≤ x) : g.F x - g.F s ≤ x-s := by
  have m : MonotoneOn (fun z => z - g.F z) (Ici 0) := by
    apply g.mono_of_cells
    · intro i hi u hu
      dsimp only [pt,mix]
      rw [g.affine _ hi _ hu]
      ring
    · intro i hi
      linarith only [(g.slopes i hi).2]
    · intro x hx y hy hxy
      dsimp only
      rw [g.flat _ hx, g.flat _ hy]
      exact sub_le_sub hxy le_rfl
  linarith only [m hs (hs.trans h) h]

end Sharp.FO.Polygon
