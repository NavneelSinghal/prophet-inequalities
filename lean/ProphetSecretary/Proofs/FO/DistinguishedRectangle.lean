module

public import ProphetSecretary.Proofs.FO.DistinguishedUniform
public import ProphetSecretary.Proofs.FO.ArrivalPrefix
public import ProphetSecretary.Proofs.FO.ArrivalMonotone

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Classical Topology

namespace Sharp.FO.Big
open Polygon

variable {n : ℕ} {a : Fin n → ℝ} {X : Family n}

/-- The compact region of (fastest speed, remaining squared mass)
in free-order.tex:1737–1746. -/
def Region (d v : ℝ) :=
  d ∈ Icc (0.01:ℝ) 0.802 ∧ max 0 (0.01-d^2) ≤ v ∧
    v ≤ min (1/4) (min (d-d^2) ((1-d)^2))

lemma in_region (ha : Speeds a) (hq : 0.01 ≤ q a)
    (k : Fin n) (hk : ∀ i, a i ≤ a k) (hd : a k ≤ 0.802) : Region (a k) (other a k) := by
  have qeq : (a k)^2 + other a k = q a :=
    Finset.add_sum_erase Finset.univ (fun i => (a i)^2) (Finset.mem_univ _)
  have sup : q a ≤ a k := calc
    _ ≤ ∑ i, a i * a k := Finset.sum_le_sum (fun i _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hk i) (ha.1 i).le)
    _ = _ := by rw [← Finset.sum_mul,ha.2,one_mul]
  have v : other a k ≤ (1-a k)^2 := by
    rw [← sum_other ha k,sq,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => (ha.1 j).le) hi)
      (ha.1 i).le
  refine ⟨⟨hq.trans sup,hd⟩,max_le (other_nonneg _ _) (by linarith),le_min ?_ (le_min ?_ v)⟩
  · nlinarith only [qeq,sup,sq_nonneg (a k-1/2)]
  · linarith

def excess (X : Family n) (g : ℝ) (a : Fin n → ℝ) (k : Fin n) (B : ℝ) :=
  (1+B)*a k*(load X g a k-1) +
    ∑ i ∈ Finset.univ.erase k, (1+2*a i)*a i*(load X g a i-1)

/-- The upper bound on the weighted excess for an entire rectangle.
The shape of the profile enters only through the final integral. -/
theorem box_bound (p : LocalScore) (hX : Regular X) (ha : Speeds a) (hc : compactY p)
    (k : Fin n) (hk : ∀ i, a i ≤ a k) (hb : 2*a k ≤ p.B)
    {d v : ℝ} (hd : d ≤ a k) (hd' : a k < 1) (hv : 0 ≤ v) (hv' : v ≤ other a k)
    (ht : 0 ≤ tau p d v) :
    excess X p.a a k p.B ≤ -1-p.B*d*(1-p.cost*p.a)-tau p d v*v+interceptInt p p.B+
      (∫ x in Ioi (0:ℝ), p.f x (profile X a x)) := by
  let β (i : Fin n) := if i = k then p.B else 2*a i
  have e : β k = p.B := by simp [β]
  have e' (i : Fin n) (hi : i ∈ Finset.univ.erase k) : β i = 2*a i :=
    ite_eq_right (Finset.mem_erase.mp hi).1
  have bs (i : Fin n) : β i ∈ Icc 0 p.B := by
    by_cases h : i=k
    · rw [h,e]; exact ⟨p.hB,le_rfl⟩
    rw [e' i (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)]
    exact ⟨mul_nonneg (by norm_num) (ha.1 i).le,by linarith only [hk i,hb]⟩
  have eq : (∑ i, β i*a i) = p.B*a k + 2*other a k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),e,other,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [e' i hi,sq,mul_assoc]
  have ei : (∑ i, interceptInt p (β i)) =
      interceptInt p p.B + ∑ i ∈ Finset.univ.erase k, interceptInt p (2*a i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),e]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [e' i hi]
  have score := dual_big p hX ha hc β bs
  rw [eq, ei, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),e] at score
  have rev : excess X p.a a k p.B =
      (1+p.B)*a k*(load X p.a a k-1) +
      ∑ i ∈ Finset.univ.erase k, (1+β i)*a i*(load X p.a a i-1) := by
    unfold excess
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [e' i hi]
  rw [rev]
  have b := mul_le_mul_of_nonneg_left hv' ht
  have c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd p.hB)
    (sub_nonneg.mpr ((mul_le_of_le_one_left p.ha.1.le p.hc.2).trans p.ha.2.le))
  unfold tau at b ⊢
  linarith only [score,b,c,small_integrals p hc ha k hd hd' hv hv']

/-- The arithmetic data are used through these conditions on each closed
rectangle. The majorization condition is independent of the laws. -/
structure Box where
  d₀ : ℝ
  d₁ : ℝ
  v₀ : ℝ
  v₁ : ℝ
  p : LocalScore
  g : Polygon
  D : ℕ → ℝ

def Box.covers (b : Box) (d v : ℝ) := d ∈ Icc b.d₀ b.d₁ ∧ v ∈ Icc b.v₀ b.v₁

structure Box.Valid (b : Box) : Prop where
  vnonneg : 0 ≤ b.v₀
  target : b.p.a = 0.74544034
  mult : b.p.B ∈ Icc (2*b.d₁) 12
  compact : compactY b.p
  nonneg : 0 ≤ tau b.p b.d₀ b.v₀
  start : b.D 0 = 0
  dp : ∀ j ≤ b.g.m, ∀ i < j, b.D i + b.g.S b.p i j ≤ b.D j
  major : ∀ {m : ℕ} {w : Fin m → ℝ}, Speeds w → ∀ k : Fin m, (∀ i, w i ≤ w k) →
    b.covers (w k) (other w k) → ∀ s > 0, s*(1-∏ i, max (1-w i/s) 0) ≤ b.g.F s
  gap : b.D b.g.m + interceptInt b.p b.p.B - 1 - b.p.B*b.d₀*(1-b.p.cost*b.p.a) -
    tau b.p b.d₀ b.v₀*b.v₀ < -0.000004

theorem on_box (hX : Regular X) (ha : Speeds a) (k : Fin n) (hk : ∀ i, a i ≤ a k)
    (hd : a k ≤ 0.802) {b : Box} (hb : b.Valid) (hc : b.covers (a k) (other a k)) :
    excess X b.p.a a k b.p.B < -0.000004 := by
  have pref (s : ℝ) (hs : 0 ≤ s) : (∫ x in (0:ℝ)..s, profile X a x) ≤ b.g.F s := by
    rcases hs.eq_or_lt with rfl|hs
    · simp [b.g.zero]
    exact (profile_prefix_le hX ha hs).trans (hb.major ha k hk hc s hs)
  have budget := b.g.partition_bound_proved b.p _ (profile_anti hX ha) (profile_mem hX ha)
    (profile_mass hX ha) pref b.D hb.start hb.dp
  apply lt_of_le_of_lt (box_bound b.p hX ha hb.compact k hk (by linarith only [hb.mult.1,hc.1.2])
    hc.1.1 (by linarith) hb.vnonneg hc.2.1 hb.nonneg)
  linarith only [budget,hb.gap]

/-- Proposition bigclockprop, given the certified rectangle cover. -/
theorem distinguished_of_cover (hroot : root ∈ Ioo (0.74544032:ℝ) 0.74544034)
    (cover : ∀ d v, Region d v → ∃ b : Box, b.Valid ∧ b.covers d v)
    (X : Family n) (hX : Regular X) (a : Fin n → ℝ) (ha : Speeds a)
    (hq : 0.01 ≤ q a) (k : Fin n) (hk : ∀ i, a i ≤ a k) (hd : a k ≤ 0.802) :
    ∃ B ∈ Icc (2*a k) 12, (1+B)*a k*(load X root a k-1) +
      (∑ i ∈ Finset.univ.erase k, (1+2*a i)*a i*(load X root a i-1)) < -0.000004 := by
  obtain ⟨b,hb,hc⟩ := cover _ _ (in_region ha hq k hk hd)
  refine ⟨b.p.B,⟨by linarith only [hb.mult.1,hc.1.2],hb.mult.2⟩,?_⟩
  have hr : root ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hroot.1],by linarith [hroot.2]⟩
  have mono := load_mono hX ha hr b.p.ha (by linarith only [hroot.2,hb.target])
  apply lt_of_le_of_lt _ (on_box hX ha k hk hd hb hc)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (sub_le_sub (mono _) le_rfl)
      (mul_nonneg (add_nonneg zero_le_one b.p.hB) (ha.1 k).le)
  · apply Finset.sum_le_sum
    intro i _
    have := ha.1 i
    exact mul_le_mul_of_nonneg_left (sub_le_sub (mono _) le_rfl) (by positivity)

end Sharp.FO.Big
