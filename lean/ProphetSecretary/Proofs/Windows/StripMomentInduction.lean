module

public import ProphetSecretary.Proofs.Windows.StripMomentCell
public import ProphetSecretary.Proofs.Windows.StripMoment
public import ProphetSecretary.Proofs.Windows.StripPrefixGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The normalized moments on a prefix of the mesh. The first update
starts with a zero-length prefix, so its normalization factor is zero. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.PackedMoment
open Set MeasureTheory Single Strip StripChord Strip.GridCost

def Exact (a : Test) (i x : ℕ) :=
  (x:ℝ) = 8000000000000 * ∫ z in (0:ℝ)..a.t i, a.p.L z

def G (a : Test) (i x : ℕ) := distance a.p.L (a.t i) (8000000000000/x)

def momentN (a : Test) (i x : ℕ) (F : ℝ → ℝ) (h : ℕ) :=
  ∫ t in (0:ℝ)..a.t i, (1000000000000*F t)*G a i x t^h

variable {a : Test} {i x y : ℕ}

private theorem cont (v : Grid.Valid a) (hi : i ≤ a.m) (x : ℕ) :
    ContinuousOn (G a i x) (Icc 0 (a.t i)) := by
  have hh := v.t_unit hi
  have hc := intervalIntegral.continuousOn_primitive_interval_left
    (a := 0) (b := a.t i) (μ := volume) (f := a.p.L) (by
      rw [uIcc_of_le hh.1]
      exact (v.hp.1.1.mono (Icc_subset_Icc le_rfl hh.2)).integrableOn_Icc)
  rw [uIcc_of_le hh.1] at hc
  exact continuousOn_const.mul hc

private theorem intL (v : Grid.Valid a) {l r : ℝ} (hl : l ∈ unit) (hr : r ∈ unit) :
    IntervalIntegrable a.p.L volume l r :=
  (v.hp.1.1.mono (uIcc_subset_Icc hl hr)).intervalIntegrable

private theorem distance_facts (v : Grid.Valid a) (hi : i ≤ a.m) (hx : Exact a i x)
    {t : ℝ} (ht : t ∈ Icc 0 (a.t i)) :
    G a i x t ∈ Icc (0:ℝ) 1 ∧
    (x:ℝ)*G a i x t = 8000000000000 * ∫ u in t..a.t i, a.p.L u := by
  have hr := v.t_unit hi
  have hs : Icc (0:ℝ) (a.t i) ⊆ unit := Icc_subset_Icc le_rfl hr.2
  have hn := intervalIntegral.integral_nonneg ht.2 (f := a.p.L) (μ := volume)
    (fun z hz => (v.L (hs ⟨ht.1.trans hz.1,hz.2⟩)).le)
  have hn' := intervalIntegral.integral_nonneg ht.1 (f := a.p.L) (μ := volume)
    (fun z hz => (v.L (hs ⟨hz.1,hz.2.trans ht.2⟩)).le)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intL v ⟨le_rfl,zero_le_one⟩ (hs ht)) (intL v (hs ht) hr)
  unfold Exact at hx
  unfold G distance
  have hu : 8000000000000 * (∫ u in t..a.t i, a.p.L u) ≤ (x:ℝ) := by
    linarith only [hx,hadd,hn']
  rcases Nat.eq_zero_or_pos x with rfl|hp
  · norm_num at hu ⊢
    linarith only [hu,hn]
  have hp' : (0:ℝ) < x := by exact_mod_cast hp
  rw [div_mul_eq_mul_div]
  exact ⟨⟨div_nonneg (mul_nonneg (by norm_num) hn) hp'.le,(div_le_one hp').mpr hu⟩,
    mul_div_cancel₀ _ hp'.ne'⟩

private theorem Hnn (v : Grid.Valid a) {t : ℝ} (ht : t ∈ unit) : 0 ≤ a.p.H t := by
  have hh := H_mono v.hp (show (0:ℝ) ∈ unit from ⟨le_rfl,zero_le_one⟩) ht ht.1
  simpa only [Weights.H,intervalIntegral.integral_same] using hh

private theorem boundedQ (v : Grid.Valid a) (hi : i ≤ a.m) (hx : Exact a i x) (h : ℕ) :
    momentN a i x a.p.H h ≤ momentN a i x a.p.H 0 := by
  have hr := v.t_unit hi
  have hs : Icc (0:ℝ) (a.t i) ⊆ unit := Icc_subset_Icc le_rfl hr.2
  have ii (k : ℕ) : IntervalIntegrable
      (fun z => 1000000000000*a.p.H z*G a i x z^k) volume 0 (a.t i) :=
    ((continuousOn_const.mul ((H_cont v.hp).mono hs)).mul
      ((cont v hi x).pow k)).intervalIntegrable_of_Icc hr.1
  apply intervalIntegral.integral_mono_on hr.1 (ii h) (ii 0)
  intro z hz
  have hd := (distance_facts v hi hx hz).1
  rw [pow_zero]
  exact mul_le_mul_of_nonneg_left (pow_le_one₀ hd.1 hd.2)
    (mul_nonneg (by norm_num) (Hnn v (hs hz)))

private theorem split_prefix (v : Grid.Valid a) (hi : i < a.m)
    (hx : Exact a i x) (hy : Exact a (i+1) y) (hxy : x ≤ y)
    (F : ℝ → ℝ) (hf : ContinuousOn F unit) (h : ℕ) :
    shifted x y h (momentN a i x F) =
      (momentN a (i+1) y F h -
        1000000000000 * (∫ t in a.t i..a.t (i+1), F t * G a (i+1) y t^h)) * (y:ℝ)^h := by
  have hl := v.t_unit hi.le
  have hr := v.t_unit hi
  have hlr := (v.t_mono (Nat.lt_succ_self i)).le
  have hs : Icc (0:ℝ) (a.t i) ⊆ unit := Icc_subset_Icc le_rfl hl.2
  have hc : ContinuousOn (fun z => 1000000000000*F z*G a (i+1) y z^h)
      (Icc 0 (a.t (i+1))) :=
    (continuousOn_const.mul (hf.mono (Icc_subset_Icc le_rfl hr.2))).mul ((cont v hi y).pow h)
  have he (t : ℝ) (ht : t ∈ Icc 0 (a.t i)) :
      ((y-x : ℕ) : ℝ) + x * G a i x t = y * G a (i+1) y t := by
    rw [Nat.cast_sub hxy, (distance_facts v hi.le hx ht).2,
      (distance_facts v hi hy ⟨ht.1,ht.2.trans hlr⟩).2]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intL v (hs ht) hl) (intL v hl hr)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (intL v ⟨le_rfl,zero_le_one⟩ hl) (intL v hl hr)
    unfold Exact at hx hy
    linarith only [hx,hy,h1,h2]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono (Icc_subset_Icc le_rfl hlr)).intervalIntegrable_of_Icc (μ := volume) hl.1)
    ((hc.mono (Icc_subset_Icc hl.1 le_rfl)).intervalIntegrable_of_Icc hlr)
  unfold momentN
  rw [shifted_integral x y h _ (fun t => 1000000000000 * F t) (G a i x)
    (fun k _ => ((continuousOn_const.mul (hf.mono hs)).mul
      ((cont v hi.le x).pow k)).intervalIntegrable_of_Icc hl.1), ← hadd,
      ← intervalIntegral.integral_const_mul]
  have e : (fun t => 1000000000000 * (F t * G a (i+1) y t ^ h)) =
      (fun t => 1000000000000 * F t * G a (i+1) y t ^ h) := by
    funext t; exact (mul_assoc ..).symm
  rw [e, add_sub_cancel_right, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hl.1]
  intro t ht
  dsimp only
  rw [he t ht,mul_pow]
  ring

def State (a : Test) (i x z : ℕ) :=
  ∀ h ≤ 24, (read48 z (96*h) : ℝ) ≤ momentN a i x (fun _ => 1) h ∧
    momentN a i x a.p.H h ≤ (read48 z (96*h+48) : ℝ)

def Update (x y m ds z w : ℕ) :=
  ∀ h ≤ 24, let s := dot z x y h
    read48 w (96*h) = low s / 1000000000000 + cellT m y h ∧
    read48 w (96*h+48) =
      up (middle s + (1000000000000-high s)*read48 z 48) 1000000000000 +
      cellQ (y-x) y ds h

theorem initial (a : Test) (x : ℕ) : State a 0 x 0 := by
  intro h _
  simp [momentN, Test.t, read48]

theorem state_step (ha : a.valid) (hm : Kernel.Mesh a) (hm₀ : a.m = 4000)
    (hi : i < a.m) (hx : Exact a i x) (hy : Exact a (i+1) y)
    {u w ds z z' : ℕ} (hadd : y = x + (u+w)) (hpos : 0 < y)
    (hu : a.p.L (a.t i) = (u:ℝ)/1000000000)
    (hw : a.p.L (a.t (i+1)) = (w:ℝ)/1000000000)
    (hds : a.p.H (a.t i) + a.p.H (a.t (i+1)) = (ds:ℝ)/4000000000000)
    (prev : State a i x z) (upd : Update x y (u+3*w) ds z z') :
    State a (i+1) y z' := by
  have v : Grid.Valid a := ⟨ha⟩
  have hxy : x ≤ y := by omega
  intro h hh
  obtain ⟨hu₁,hu₂⟩ := upd h hh
  obtain ⟨ht,hq⟩ := shift_bounds z h hxy hpos
    (momentN a i x (fun _ => 1)) (momentN a i x a.p.H)
    (fun j hj => (prev j (hj.trans hh)).1)
    (fun j hj => (prev j (hj.trans hh)).2)
    (fun j _ => boundedQ v hi.le hx j)
  rw [split_prefix v hi hx hy hxy _ continuousOn_const h, mul_left_comm,
    ← mul_assoc] at ht
  rw [split_prefix v hi hx hy hxy _ (H_cont v.hp) h, ← mul_assoc] at hq
  have hp := pow_pos (show (0:ℝ) < y by exact_mod_cast hpos) h
  have ht' := (mul_le_mul_iff_left₀ hp).mp ht
  have hq' := (mul_le_mul_iff_left₀ hp).mp hq
  obtain ⟨ct,cq⟩ := cell_contribution ha hm hm₀ hi u w ds hpos hu hw hds h
  rw [hu₁,hu₂,show y-x = u+w by omega,Nat.cast_add,Nat.cast_add]
  constructor
  · refine (add_le_add_left (down_le _ (by decide : 0 < 1000000000000)) _).trans ?_
    simp only [one_mul] at ht'
    norm_num only [Nat.cast_ofNat]
    unfold G at ht'
    linarith only [ht',ct]
  · refine le_trans ?_ (add_le_add_left (le_up _ (by decide : 0 < 1000000000000)) _)
    norm_num only [Nat.cast_ofNat]
    unfold G at hq'
    linarith only [hq',cq]

def ordinate (p : Input) (i : ℕ) := (p.d.L i).toNat
def numerator (p : Input) (i : ℕ) := (pairSum p.d.L i).toNat
def heightSum (p : Input) (i : ℕ) :=
  (subtotal p.weight i + subtotal p.weight (i+1)).toNat

variable {p : Input} {r : Row}

private theorem ordinate_pos (ha : (p.full r).valid) (hi : i ≤ 4000) :
    0 < p.d.L i := by
  have val : Grid.Valid (p.full r) := ⟨ha⟩
  have hu : (p.full r).p.L ((p.full r).t i) = scaled p.d.L i := p.left r i
  have h := val.L (val.t_unit hi)
  rw [hu, scaled] at h
  have ht : (0:ℝ) < p.d.L i := (div_pos_iff_of_pos_right (by norm_num [S])).mp h
  exact_mod_cast ht

private theorem ordinate_eq (ha : (p.full r).valid) (hi : i ≤ 4000) :
    (p.full r).p.L ((p.full r).t i) = (ordinate p i : ℝ)/1000000000 := by
  have hu : (p.full r).p.L ((p.full r).t i) = scaled p.d.L i := p.left r i
  have he : (ordinate p i : ℝ) = (p.d.L i : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (ordinate_pos ha hi).le
  rw [hu,he]
  norm_num [scaled,S]

private theorem heightSum_eq (ha : (p.full r).valid) (hi : i < 4000) :
    (p.full r).p.H ((p.full r).t i) + (p.full r).p.H ((p.full r).t (i+1)) =
    (heightSum p i : ℝ)/4000000000000 := by
  have val : Grid.Valid (p.full r) := ⟨ha⟩
  have hh (j : ℕ) (hj : j ≤ 4000) : 0 ≤ subtotal p.weight j := by
    have he := Hnn val (val.t_unit hj)
    rw [p.H_node r hj] at he
    rw [le_div_iff₀ (by norm_num [S]),zero_mul] at he
    exact_mod_cast he
  have hs : (heightSum p i : ℝ) = ((subtotal p.weight i + subtotal p.weight (i+1) : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (add_nonneg (hh _ hi.le) (hh _ hi))
  rw [p.H_node r hi.le,p.H_node r hi,hs]
  norm_num [S]
  ring

private theorem pair_nn (ha : (p.full r).valid) (hi : i ≤ 4000) :
    0 ≤ pairSum p.d.L i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [pairSum_succ]
    exact add_nonneg (ih (Nat.le_of_succ_le hi)) (add_nonneg
      (ordinate_pos ha (Nat.le_of_succ_le hi)).le (ordinate_pos ha hi).le)

theorem numerator_eq (ha : (p.full r).valid) (hi : i ≤ 4000) :
    Exact (p.full r) i (numerator p i) := by
  have h := p.zeta_L r 1 (Nat.zero_le i) hi
  rw [ζ, WeightsMesh.node_zero,show pairSum p.d.L 0 = 0 from rfl,sub_zero] at h
  have he : (numerator p i : ℝ) = (pairSum p.d.L i : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (pair_nn ha hi)
  rw [Exact,he]
  norm_num [S] at h
  linarith only [h]

theorem numerator_succ (ha : (p.full r).valid) (hi : i < 4000) :
    numerator p (i+1) = numerator p i + (ordinate p i + ordinate p (i+1)) ∧
    0 < numerator p (i+1) := by
  unfold numerator ordinate
  rw [pairSum_succ]
  have hx := pair_nn ha hi.le
  have hu := ordinate_pos ha hi.le
  have hv : 0 < p.d.L (i+1) := ordinate_pos ha hi
  omega

def Updates (p : Input) (z : ℕ → ℕ) (i : ℕ) :=
  Update (numerator p i) (numerator p (i+1)) (ordinate p i+3*ordinate p (i+1))
    (heightSum p i) (z i) (z (i+1))

/-- Every checked prefix gives normalized bounds for the next update. -/
theorem state_at (ha : (p.full r).valid) {z : ℕ → ℕ} (h0 : z 0 = 0)
    (hi : i ≤ 4000) (check : ∀ j < i, Updates p z j) :
    State (p.full r) i (numerator p i) (z i) := by
  induction i with
  | zero => rw [h0]; exact initial _ _
  | succ i ih =>
    have hs := (p.shape r).mesh (p.size r)
    obtain ⟨he,hp⟩ := numerator_succ ha hi
    exact state_step ha ⟨hs.L,hs.H⟩ rfl hi (numerator_eq ha (Nat.le_of_succ_le hi))
      (numerator_eq ha hi) he hp (ordinate_eq ha (Nat.le_of_succ_le hi))
      (ordinate_eq ha hi) (heightSum_eq ha hi)
      (ih (Nat.le_of_succ_le hi) (fun j hj => check j (Nat.lt_succ_of_lt hj)))
      (check i (Nat.lt_succ_self _))

def read40 (a i : ℕ) := Nat.land (Nat.shiftRight a i) 1099511627775

def Output (x z q : ℕ) :=
  ∀ h ≤ 24,
    read40 q (80*h) = read48 z (96*h) * powDown x 8000000000000 h / 1000000000000000 ∧
    read40 q (80*h+40) = up (read48 z (96*h+48) * powUp x 8000000000000 h) 1000000000000000

private theorem unnormalize (v : Grid.Valid a) (hi : i ≤ a.m) (hx : Exact a i x)
    (F : ℝ → ℝ) (h : ℕ) :
    momentN a i x F h * ((x:ℝ)/8000000000000)^h =
      1000000000000 * ∫ t in (0:ℝ)..a.t i, F t * (∫ u in t..a.t i, a.p.L u)^h := by
  rw [momentN, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (v.t_unit hi).1]
  intro t ht
  have he : G a i x t * ((x:ℝ)/8000000000000) = ∫ u in t..a.t i, a.p.L u := by
    linarith only [(distance_facts v hi hx ht).2]
  dsimp only
  rw [mul_assoc, ← mul_pow, he, mul_assoc]

/-- The two columns at a node satisfy exactly the moment inequalities
used by the kernel anchor, in units of one billionth. -/
theorem table_bounds (ha : (p.full r).valid) {z : ℕ → ℕ} (h0 : z 0 = 0)
    (hi : i ≤ 4000) (check : ∀ j < i, Updates p z j)
    {q : ℕ} (out : Output (numerator p i) (z i) q) {h : ℕ} (hh : h ≤ 24) :
    let b := (p.full r).t i
    let f := (p.full r).p
    (read40 q (80*h) : ℝ)/1000000000 ≤ (∫ t in (0:ℝ)..b, (∫ u in t..b, f.L u)^h) ∧
    (∫ t in (0:ℝ)..b, f.H t * (∫ u in t..b, f.L u)^h) ≤ (read40 q (80*h+40) : ℝ)/1000000000 := by
  obtain ⟨ht,hq⟩ := state_at ha h0 hi check h hh
  have val : Grid.Valid (p.full r) := ⟨ha⟩
  have he := numerator_eq ha hi
  obtain ⟨hl,hu⟩ := scale (read48 (z i) (96*h)) (read48 (z i) (96*h+48)) (numerator p i) h
    (T := momentN (p.full r) i (numerator p i) (fun _ => 1) h / 1000000000000)
    (Q := momentN (p.full r) i (numerator p i) (p.full r).p.H h / 1000000000000)
    (by linarith only [ht]) (by linarith only [hq])
  have et := unnormalize val hi he (fun _ => 1) h
  have eq := unnormalize val hi he (p.full r).p.H h
  simp only [one_mul] at et
  dsimp only
  rw [(out h hh).1,(out h hh).2]
  exact ⟨by linarith only [hl,et],by linarith only [hu,eq]⟩

def lowerT (q h : ℕ) := (read40 q (80*h) : ℝ)/1000000000
def upperQ (q h : ℕ) := (read40 q (80*h+40) : ℝ)/1000000000

theorem anchor (ha : (p.full r).valid) {z : ℕ → ℕ} (h0 : z 0 = 0)
    (hi : i ≤ 4000) (check : ∀ j < i, Updates p z j)
    {q : ℕ} (out : Output (numerator p i) (z i) q)
    {b : ℝ} (hb : 0 ≤ b) (hm : b * numerator p i ≤ 6400000000000) :
    let a := p.full r
    let Y := a.t i
    Positive a.p.L b Y ∧ Kernel.polyT 24 (lowerT q) b ≤ Kernel.theta a b Y ∧
    Kernel.polyA 24 (lowerT q) b ≤ mass a.p.L b Y ∧
    moment a.p a.p.L b Y ≤ Kernel.polyC 24 (upperQ q) b := by
  have val : Grid.Valid (p.full r) := ⟨ha⟩
  have he := numerator_eq ha hi
  unfold Exact at he
  rw [he] at hm
  exact Kernel.anchor_bounds (Kernel.setup ha) (val.t_unit hi) hb (by linarith only [hm])
    (by decide : 19 ≤ 24) (fun _ hh => (table_bounds ha h0 hi check out hh).1)
    (fun _ hh => (table_bounds ha h0 hi check out hh).2)

end Sharp.Windows.StripDP.PackedMoment
