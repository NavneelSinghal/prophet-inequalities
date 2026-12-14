module

public import ProphetSecretary.Proofs.FO.PolygonScore

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Polygon

/-- free-order.tex §blocks. Transfer mass between two adjacent steps, holding
the third height w fixed. Moving one way ends when the two steps merge.
Moving the other way ends when the prefix is tight or the last two merge.
A convex score cannot exceed the larger of its two endpoint values. -/
lemma transfer {a b C t v w K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hC : C ≤ a) (ht : a*t ≤ C) (htv : v ≤ t) (hvw : w ≤ v) (hw : 0 ≤ w)
    (U V : ℝ → ℝ) (hU : ConvexOn ℝ unitI U) (hV : ConvexOn ℝ unitI V)
    (bound : ∀ i j : ℝ, a*i+b*j = a*t+b*v → w ≤ j → j ≤ i → a*i ≤ C →
      i = j ∨ a*i = C ∨ j = w → U i + V j ≤ K) :
    U t + V v ≤ K := by
  let M := a*t+b*v
  let l := M/(a+b)
  let r := min (C/a) ((M-b*w)/a)
  let y (x : ℝ) := (M-a*x)/b
  have hlt : l ≤ t := (div_le_iff₀ (by positivity : 0 < a+b)).mpr
    (by unfold M; nlinarith only [mul_le_mul_of_nonneg_left htv hb.le])
  have htr : t ≤ r := le_min ((le_div_iff₀ ha).mpr (by linarith))
    ((le_div_iff₀ ha).mpr (by unfold M; nlinarith only [mul_le_mul_of_nonneg_left hvw hb.le]))
  have spec (x : ℝ) (hx : x ∈ Icc l r) :
      a*x + b*y x = M ∧ w ≤ y x ∧ y x ≤ x ∧ a*x ≤ C := by
    refine ⟨by unfold y; rw [mul_div_cancel₀ _ hb.ne']; ring,
      (le_div_iff₀ hb).mpr ?_, (div_le_iff₀ hb).mpr ?_, ?_⟩
    · linarith only [(le_div_iff₀ ha).mp (hx.2.trans (min_le_right _ _))]
    · linarith only [(div_le_iff₀ (add_pos ha hb)).mp hx.1]
    · linarith only [(le_div_iff₀ ha).mp (hx.2.trans (min_le_left _ _))]
  have mem (x : ℝ) (hx : x ∈ Icc l r) : x ∈ unitI ∧ y x ∈ unitI := by
    obtain ⟨-, h1, h2, h3⟩ := spec x hx
    have h4 : x ≤ 1 := (mul_le_mul_iff_right₀ ha).mp (by simpa using h3.trans hC)
    exact ⟨⟨hw.trans (h1.trans h2), h4⟩, hw.trans h1, h2.trans h4⟩
  have cv : ConvexOn ℝ (Icc l r) (fun x => U x + V (y x)) := by
    refine ⟨convex_Icc l r, ?_⟩
    intro x hx z hz c d hc hd hcd
    have u := hU.2 (mem x hx).1 (mem z hz).1 hc hd hcd
    have vv := hV.2 (mem x hx).2 (mem z hz).2 hc hd hcd
    simp only [smul_eq_mul] at u vv ⊢
    rw [show y (c*x+d*z) = c*y x+d*y z by
      unfold y; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      congr 1; linear_combination -M * hcd]
    linarith only [u,vv]
  have lr := hlt.trans htr
  have hl := spec l (left_mem_Icc.mpr lr)
  have hr := spec r (right_mem_Icc.mpr lr)
  have L := bound l _ hl.1 hl.2.1 hl.2.2.1 hl.2.2.2 (.inl (by
    apply (eq_div_iff hb.ne').mpr
    linarith only [(div_mul_cancel₀ M (add_pos ha hb).ne' : l*(a+b) = M)]))
  have R := bound r _ hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 (.inr (by
    rcases min_choice (C/a) ((M-b*w)/a) with h|h
    · left; unfold r; rw [h, mul_div_cancel₀ _ ha.ne']
    · right; unfold r y; rw [h, mul_div_cancel₀ _ ha.ne']
      exact (div_eq_iff hb.ne').mpr (by ring)))
  have out := (cv.le_max_of_mem_Icc (left_mem_Icc.mpr lr) (right_mem_Icc.mpr lr)
    ⟨hlt,htr⟩).trans (max_le L R)
  rwa [show y t = v from (div_eq_iff hb.ne').mpr (by unfold M; ring)] at out

/-- A nonincreasing mesh profile. Starting at s with accumulated mass m,
its first height is t and its score is z. We only need prefix constraints
at mesh nodes: concavity implies the others on each constant piece. -/
inductive Mesh (g : Polygon) (A : ℝ → ℝ → ℝ) (e : ℝ) :
    ℕ → ℝ → ℝ → ℝ → ℝ → Prop
  | stop : Mesh g A e 0 e (g.F e) 0 0
  | step {n : ℕ} {s m x t v z : ℝ} (hs : 0 ≤ s) (h : s < x)
      (hm : m ≤ g.F s) (ht : v ≤ t) (hu : t ≤ 1)
      (rest : Mesh g A e n x (m + (x-s)*t) v z) :
      Mesh g A e (n+1) s m t (A x t - A s t + z)

variable {g : Polygon} {A : ℝ → ℝ → ℝ} {D : ℝ → ℝ} {e s m t z : ℝ} {n : ℕ}

lemma Mesh.valid (h : Mesh g A e n s m t z) : m ≤ g.F s ∧ 0 ≤ t := by
  induction h with
  | stop => exact ⟨le_rfl, le_rfl⟩
  | step _ _ hm ht _ _ ih => exact ⟨hm, ih.2.trans ht⟩

/-- Instead of using a general compact-polytope theorem, recurse directly
on the number of pieces. This constructs the paper's vertex reduction
by successively applying the two endpoint transfers above. -/
theorem mesh_bound
    (hm : MonotoneOn g.F (Ici 0))
    (hw : ∀ s x : ℝ, 0 ≤ s → s ≤ x → g.F x - g.F s ≤ x-s)
    (cv : ∀ s x : ℝ, 0 ≤ s → s < x → ConvexOn ℝ unitI (fun u => A x u - A s u))
    (chord : ∀ s x t : ℝ, 0 ≤ s → s < x → t ∈ unitI → g.F s+(x-s)*t = g.F x →
      A x t - A s t ≤ D x - D s)
    (profile : Mesh g A e n s m t z) (tight : m = g.F s) : z ≤ D e - D s := by
  induction n generalizing s m t z with
  | zero => cases profile; simp
  | succ n ih =>
    subst m
    cases profile with
    | @step _ _ _ x _ v z' hs hsx _ htv ht rest =>
      have hx := hs.trans hsx.le
      by_cases h : g.F s + (x-s)*t = g.F x
      · exact (add_le_add (chord s x t hs hsx ⟨rest.valid.2.trans htv,ht⟩ h)
          (ih rest h)).trans (by linarith)
      generalize hrest : g.F s + (x-s)*t = M at rest
      cases rest with
      | stop => contradiction
      | @step k _ _ y _ w Z _ hxy hcap hvw _ tail =>
        subst M
        have hy := hx.trans hxy.le
        have h1 := sub_pos.mpr hsx
        have h2 := sub_pos.mpr hxy
        rw [← add_assoc, ← le_sub_iff_add_le]
        apply transfer h1 h2 (hw s x hs hsx.le) (le_sub_iff_add_le'.mpr hcap)
          htv hvw tail.valid.2 _ _ (cv s x hs hsx) (cv x y hx hxy)
        intro i j mass jw ij cap bd
        have im : i ≤ 1 := (mul_le_mul_iff_right₀ h1).mp
          (by simpa using cap.trans (hw s x hs hsx.le))
        have im0 := tail.valid.2.trans (jw.trans ij)
        have tail' : Mesh g A e k y (g.F s + (x-s)*i + (y-x)*j) w Z := by
          rw [add_assoc, mass, ← add_assoc]
          exact tail
        have pref := le_sub_iff_add_le'.mp cap
        rw [le_sub_iff_add_le, add_assoc]
        by_cases hit : (x-s)*i = g.F x - g.F s
        · have first := chord s x i hs hsx ⟨im0,im⟩ (by linarith)
          have second := ih (Mesh.step hx hxy pref jw (ij.trans im) tail') (by linarith)
          linarith only [first, second]
        rcases bd with eq|eq|eq
        · subst j
          rw [show g.F s + (x-s)*i + (y-x)*i = g.F s + (y-s)*i by ring] at tail'
          have merged := ih (Mesh.step hs (hsx.trans hxy) le_rfl jw im tail') rfl
          linarith only [merged]
        · contradiction
        · subst j
          generalize hmass : g.F s + (x-s)*i + (y-x)*w = M at tail'
          cases tail' with
          | stop =>
            have := hm (mem_Ici.mpr hx) (mem_Ici.mpr hy) hxy.le
            exfalso; apply hit; linarith
          | @step k _ _ b _ u Y _ hyb _ hwu hw' r =>
            have r' : Mesh g A e k b (g.F s + (x-s)*i + (b-x)*w) u Y := by
              rw [← hmass] at r
              convert r using 1
              ring
            have merged := ih (Mesh.step hs hsx le_rfl ij im
              (Mesh.step hx (hxy.trans hyb) pref hwu hw' r')) rfl
            linarith only [merged]

end Sharp.FO.Polygon
