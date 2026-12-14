module

public import ProphetSecretary.Proofs.Windows.StripPrefixGrid
public import ProphetSecretary.Proofs.Windows.StripCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact signed endpoint prices on the 4000 by 1000 mesh. We combine
both trapezoid numerators before rounding. This avoids signed divisions
and the intermediate ceiling in Charge::price. -/

@[expose] public section
open Set MeasureTheory
namespace Sharp.Windows.Strip.Endpoint
open WeightsMesh GridCost StripChord StripDP

def numerator (v P : ℕ → ℤ) (n x : ℕ) : ℤ :=
  let k := x*n/4000000
  let r : ℤ := x*n%4000000
  P k*4000000^2+r*((8000000-r)*v k+r*v (k+1))

noncomputable section

private theorem area {a : Test} {f : Fn} {v P : ℕ → ℤ} {s : ℝ} (hs : 0 < s)
    (hm : 0 < a.m) (hc : ContinuousOn f unit) (ha : Affine a f)
    (hv : ∀ i ≤ a.m, f (a.t i) = (v i:ℝ)/s)
    (hP : ∀ i ≤ a.m, P i = pairSum v i) {x : ℕ} (hx : x < 4000000) :
    (∫ t in (0:ℝ)..((x:ℝ)/4000000), f t) =
      (numerator v P a.m x:ℝ)/(2*a.m*s*4000000^2) := by
  have hn := node_mono hm
  have hp : (0:ℝ) < a.m := by exact_mod_cast hm
  have step (i : ℕ) (hi : i < a.m) (y : ℝ) (hy : y ∈ Icc (a.t i) (a.t (i+1))) :
      (∫ t in (0:ℝ)..y, f t) - (∫ t in (0:ℝ)..a.t i, f t) =
        (y-a.t i)*(f (a.t i)+f y)/2 := by
    let d := a.m*(f (a.t (i+1))-f (a.t i))
    refine partial_trapezoid (k:=f (a.t i)-a.t i*d) (m:=d) hc
      ((node_zero _).ge.trans (hn.monotone (Nat.zero_le i)))
      ((hn.monotone hi).trans_eq (node_end hm)) hy ?_
    intro z hz
    rw [ha.at_node hm hi hz]
    unfold d
    ring
  have node (i : ℕ) (hi : i ≤ a.m) :
      (∫ t in (0:ℝ)..a.t i, f t) = (pairSum v i:ℝ)/(2*a.m*s) := by
    induction i with
    | zero => simp [node_zero,pairSum,subtotal]
    | succ i ih =>
      have e := step i hi _ (right_mem_Icc.mpr (hn.monotone (Nat.le_succ i)))
      rw [ih (by omega),hv i (by omega),hv (i+1) hi] at e
      rw [pairSum_succ]
      unfold Test.t at e ⊢
      push_cast at e ⊢
      rw [sub_eq_iff_eq_add.mp e]
      ring
  let k := x*a.m/4000000
  let r := x*a.m%4000000
  have hk : k < a.m := (Nat.div_lt_iff_lt_mul (by decide)).mpr
    ((Nat.mul_lt_mul_of_pos_right hx hm).trans_eq (Nat.mul_comm _ _))
  have hr : r < 4000000 := Nat.mod_lt _ (by decide)
  have he : (x:ℝ)*a.m = r + 4000000*(k:ℝ) := by
    exact_mod_cast (Nat.mod_add_div (x*a.m) 4000000).symm
  have hy : (x:ℝ)/4000000 ∈ Icc (a.t k) (a.t (k+1)) := by
    have h' : (r:ℝ) < 4000000 := by exact_mod_cast hr
    unfold Test.t
    push_cast
    constructor <;> field_simp <;> linarith only [he,h',Nat.cast_nonneg (α:=ℝ) r]
  have e := step k hk _ hy
  rw [node k hk.le,ha.at_node hm hk hy,hv k hk.le,hv _ hk] at e
  have ey : (x:ℝ)/4000000 - a.t k = r/(4000000*(a.m:ℝ)) := by
    unfold Test.t
    field_simp
    linarith only [he]
  rw [ey] at e
  rw [sub_eq_iff_eq_add.mp e]
  change _ = (↑(P k*4000000^2+(r:ℤ)*((8000000-r)*v k+r*v (k+1)) : ℤ):ℝ)/_
  rw [hP k hk.le]
  push_cast
  field_simp
  ring

end

structure Sums where
  D : ℕ → ℤ
  sig : ℕ → ℤ
  partialV : ℕ → ℤ

def Sums.step (s : Sums) (p : Input) (i : ℕ) := decide (
  s.D (i+1) = s.D i + p.weight i ∧
  s.sig (i+1) = s.sig i + (s.D i + s.D (i+1)) ∧
  (i < 22 → s.partialV (i+1) = s.partialV i + (p.charge i + p.charge (i+1))))

structure Sums.Valid (s : Sums) (p : Input) : Prop where
  zero : s.D 0 = 0 ∧ s.sig 0 = 0 ∧ s.partialV 0 = 0
  steps : ∀ i < 4000, s.step p i = true

def combined (s : Sums) (p : Input) (x : ℕ) :=
  22*numerator s.D s.sig 4000 x + 16000000*numerator p.charge s.partialV 22 x

def check (s : Sums) (p : Input) (i j : ℕ) (q : ℤ) : Bool :=
  if i = 0 then decide (q ≤ j*p.charge 0)
  else decide (q*(2*22*4*4000000^2*i) ≤
    combined s p (i*1000) - combined s p (i*(1000-j)))

noncomputable section
variable {p : Input} {row : Row} {s : Sums}

theorem Sums.Valid.D_eq (h : s.Valid p) (i : ℕ) (hi : i ≤ 4000) :
    s.D i = subtotal p.weight i := by
  induction i with
  | zero => exact h.zero.1
  | succ i ih =>
    have ht := h.steps i hi
    simp only [Sums.step,decide_eq_true_eq] at ht
    rw [ht.1,ih (by omega)]
    rfl

theorem combined_eq (mesh : (p.full row).valid) (h : s.Valid p) {x : ℕ} (hx : x < 4000000) :
    A (p.full row) (x/4000000) + B (p.full row) (x/4000000) =
      (combined s p x : ℝ)/(2*22*16000000*S*4000000^2) := by
  have hd := h.D_eq
  obtain ⟨⟨_,h₁,h₂⟩,ht⟩ := h
  simp only [Sums.step,decide_eq_true_eq] at ht
  have hs (i : ℕ) (hi : i ≤ 4000) : s.sig i = pairSum s.D i := by
    induction i with
    | zero => exact h₁
    | succ i ih => rw [(ht i hi).2.1,ih (by omega)]; rfl
  have hv (i : ℕ) (hi : i ≤ 22) : s.partialV i = pairSum p.charge i := by
    induction i with
    | zero => exact h₂
    | succ i ih => rw [(ht i (by omega)).2.2 hi,ih (by omega)]; rfl
  have hp := (Grid.Valid.mk mesh).hp
  have ha := area (a:=p.test row) (f:=(p.full row).p.H)
    (s:=4000*(S:ℝ)) (mul_pos (by norm_num) S_pos) (p.size row)
    (Single.H_cont hp) ((p.shape row).mesh (p.size row)).H
    (v:=s.D) (fun i hi => by rw [hd i hi]; exact p.H_node row hi) hs hx
  have hb := area (a:=chargeGrid (p.test row)) (f:=(p.full row).p.ℓ)
    S_pos (show 0 < 22 by decide) hp.2.2.2.2.2.2.1.1 (p.shape row).ell
    (v:=p.charge) (fun i _ => p.ell row i) hv hx
  unfold A B combined
  rw [ha,hb,show (p.test row).m = 4000 from rfl,show (chargeGrid (p.test row)).m = 22 from rfl]
  push_cast
  ring

theorem check_sound (mesh : (p.full row).valid) (h : s.Valid p) {i j : ℕ} {q : ℤ}
    (hi : i < 4000) (hj : j ≤ 1000) (hc : check s p i j q = true) :
    (q:ℝ)/(1000*S) ≤ Grid.J (p.full row) (i/4000) (j/1000) := by
  unfold check at hc
  split at hc
  next hz =>
    subst i
    rw [Nat.cast_zero,zero_div,price_zero]
    have he : (p.full row).p.ℓ 0 = (p.charge 0:ℝ)/S := by
      have he := p.ell row 0
      rw [node_zero] at he
      exact he
    rw [he]
    have hq := (Int.cast_le (R:=ℝ)).mpr (of_decide_eq_true hc)
    push_cast at hq
    norm_num [S]
    linarith only [hq]
  next hz =>
    have hp : (0:ℝ) < i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have ht : (i:ℝ)/4000 ≤ 1 := (div_le_one (by norm_num)).mpr (by exact_mod_cast hi.le)
    have hu : (j:ℝ)/1000 ∈ unit := ⟨by positivity,
      (div_le_one (by norm_num)).mpr (by exact_mod_cast hj)⟩
    rw [price_pos mesh (by positivity) ht hu]
    apply (le_div_iff₀ (by positivity)).mpr
    have h₀ : i*1000 < 4000000 := by omega
    have h₁ := (Nat.mul_le_mul_left i (Nat.sub_le 1000 j)).trans_lt h₀
    have ea := combined_eq mesh h h₀
    have eb := combined_eq mesh h h₁
    rw [show (↑(i*1000 : ℕ):ℝ)/4000000 = i/4000 by push_cast; ring] at ea
    rw [show (↑(i*(1000-j) : ℕ):ℝ)/4000000 = i/4000*(1-j/1000) by
      push_cast [Nat.cast_sub hj]; ring] at eb
    have hq := (Int.cast_le (R:=ℝ)).mpr (of_decide_eq_true hc)
    push_cast at hq
    norm_num [S] at ea eb ⊢
    linarith only [ea,eb,hq]

def linePrice (q z : ℤ) : Ends := ⟨q/(1000*S),z/(1000*S)⟩

/-- q and z are the proposed signed prices after subtracting the time
surcharge δ. q and z are in trillionths, δ in billionths. -/
theorem line_bound (mesh : (p.full row).valid) (h : s.Valid p) {b e j : ℕ}
    {q z δ : ℤ} {v t : ℝ} (hb : b < 4000) (he : e < 4000) (hj : j ≤ 1000)
    (hq : check s p b j (q+1000*δ) = true) (hz : check s p e j (z+1000*δ) = true)
    (hv : v ∈ Icc (0:ℝ) 1)
    (hd : line v (Grid.J (p.full row) (b/4000) (j/1000))
        (Grid.J (p.full row) (e/4000) (j/1000)) -
        Grid.J (p.full row) t (j/1000) ≤ (δ:ℝ)/S) :
    (linePrice q z).eval v ≤ Grid.J (p.full row) t (j/1000) := by
  refine Ends.of_surcharge hv ?_ ?_ hd
  · have := check_sound mesh h hb hj hq
    push_cast at this
    rw [add_div, mul_div_mul_left _ _ (by norm_num : (1000:ℝ) ≠ 0)] at this
    exact le_sub_iff_add_le.mpr this
  · have := check_sound mesh h he hj hz
    push_cast at this
    rw [add_div, mul_div_mul_left _ _ (by norm_num : (1000:ℝ) ≠ 0)] at this
    exact le_sub_iff_add_le.mpr this

end
end Sharp.Windows.Strip.Endpoint
