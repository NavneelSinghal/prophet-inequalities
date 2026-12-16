module

public import ProphetSecretary.Proofs.Windows.StripKernelPoly

/-! Each call to test or strict
compares one polynomial. Bounds on the sums of coefficients rule out carries.
The checker reads both anchors from the same three moment columns. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.StripDP.Poly
open Sharp.PackedPolynomial
set_option exponentiation.threshold 1024
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

structure Moments (R : Type) where
  t : R
  a : R
  c : R

structure Match (f : Moments ℕ) (u : ℝ) (g : Moments ℝ) : Prop where
  t : Rep 767 6 (2^305) f.t u g.t
  a : Rep 767 6 (2^305) f.a u g.a
  c : Rep 767 6 (2^305) f.c u g.c

structure Strip where
  a : ℕ
  e : ℕ
  l : ℕ
  r : ℕ
  left : ℕ
  right : ℕ
  nxt : ℕ
  r0 : ℕ
  r1 : ℕ
  h0 : ℕ
  h1 : ℕ
  et : ℕ
  ea : ℕ
  ec : ℕ
  ll : ℕ
  dl : ℕ
  k0 : ℕ
  s0 : ℕ
  b0 : ℕ
  k1 : ℕ
  s1 : ℕ
  b1 : ℕ
  k2 : ℕ
  s2 : ℕ
  b2 : ℕ

def check (z : Strip) (f g : Moments ℕ) : Bool :=
  let p := (linear (z.l-1) (z.r-1))
  let x := (Nat.add p H)
  let te := (Nat.mul (Nat.mul z.e 250000000000000000000000000000000000000000000000000000000000000000000000000000) (H^6))
  let tb := (Nat.mul (Nat.add z.a 1) 250000000000000000000000000000000000000000000000000000000000000000000000000000)
  let ee := (Nat.mul (Nat.mul z.et 888178419700125232338905334472656250000000000000000000000000000000) (H^6))
  let dc := (Nat.mul (Nat.sub g.c f.c) z.ec)
  let dt := (Nat.sub g.t f.t)
  let off := (quadratic z.k0 z.k1 z.k2)
  let speed := (quadratic z.s0 z.s1 z.s2)
  let debit := (quadratic z.b0 z.b1 z.b2)
  let base0 := (Nat.add (Nat.mul (Nat.mul (Nat.mul z.r0 888178419700125232338905334472656250000000000000000000000000000000) 1000) (H^7)) (Nat.mul p f.a))
  let d0 := (Nat.sub base0 (Nat.mul (Nat.mul (Nat.mul p z.ea) 888178419700125232338905334472656250000000000000000000000000000000) (H^6)))
  let v0 := (Nat.mul (Nat.mul (Nat.mul x (Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.mul z.r0 z.h0) 888178419700125232338905334472656250000000000000000000000000000000) 1000) (H^7)) (Nat.mul p (Nat.add (Nat.mul f.c 1125899906842624) dc)))) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000) (H^7))
  let w0 := (Nat.mul (Nat.add (Nat.mul (Nat.mul off 1000000000000000000000000000000000000000000000000000000000000000000000000000000000) (H^6)) (Nat.mul speed f.t)) 1000)
  let base1 := (Nat.add (Nat.mul (Nat.mul (Nat.mul z.r1 888178419700125232338905334472656250000000000000000000000000000000) 1000) (H^7)) (Nat.mul p g.a))
  let d1 := (Nat.sub base1 (Nat.mul (Nat.mul (Nat.mul p z.ea) 888178419700125232338905334472656250000000000000000000000000000000) (H^6)))
  let v1 := (Nat.mul (Nat.mul (Nat.mul x (Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.mul z.r1 z.h1) 888178419700125232338905334472656250000000000000000000000000000000) 1000) (H^7)) (Nat.mul p (Nat.add (Nat.mul g.c 1125899906842624) dc)))) 1000000000000000000000000000000000000000000000000000000000000000000000000000000000) (H^7))
  let w1 := (Nat.mul (Nat.add (Nat.mul (Nat.mul off 1000000000000000000000000000000000000000000000000000000000000000000000000000000000) (H^6)) (Nat.mul speed g.t)) 1000)
  let neg := (Nat.mul (Nat.mul speed (Nat.add ee (Nat.mul tb (H^6)))) 1000)
  let prod := (Nat.mul x (linear (1000-z.l) (1000-z.r)))
  (Nat.ble z.a 18446744073709551616 && (
   Nat.ble z.e 18446744073709551616 && (
   Nat.ble z.l 1000 && (
   Nat.ble z.r 1000 && (
   Nat.ble z.left 18446744073709551616 && (
   Nat.ble z.right 18446744073709551616 && (
   Nat.ble z.nxt 18446744073709551616 && (
   Nat.ble z.r0 18446744073709551616 && (
   Nat.ble z.r1 18446744073709551616 && (
   Nat.ble z.h0 18446744073709551616 && (
   Nat.ble z.h1 18446744073709551616 && (
   Nat.ble z.et 18446744073709551616 && (
   Nat.ble z.ea 18446744073709551616 && (
   Nat.ble z.ec 18446744073709551616 && (
   Nat.ble z.ll 18446744073709551616 && (
   Nat.ble z.dl 18446744073709551616 && (
   Nat.ble z.k0 18446744073709551616 && (
   Nat.ble z.s0 18446744073709551616 && (
   Nat.ble z.b0 18446744073709551616 && (
   Nat.ble z.k1 18446744073709551616 && (
   Nat.ble z.s1 18446744073709551616 && (
   Nat.ble z.b1 18446744073709551616 && (
   Nat.ble z.k2 18446744073709551616 && (
   Nat.ble z.s2 18446744073709551616 && (
   Nat.ble z.b2 18446744073709551616 && (
   test 767 6 f.c g.c && (
   strict 767 6 f.t g.t && (
   test 767 6 f.t (Nat.add te ee) && (
   test 767 6 (Nat.add (Nat.mul f.t (Nat.sub z.right z.left)) (Nat.mul dt (Nat.sub z.nxt z.left))) (Nat.mul (Nat.add te ee) (Nat.sub z.right z.left)) && (
   strict 767 7 (Nat.mul (Nat.mul (Nat.mul p z.ea) 888178419700125232338905334472656250000000000000000000000000000000) (H^6)) base0 && (
   strict 767 7 (Nat.mul (Nat.mul (Nat.mul p z.ea) 888178419700125232338905334472656250000000000000000000000000000000) (H^6)) base1 && (
   test 767 15 (Nat.add v0 (Nat.mul d0 neg)) (Nat.mul d0 w0) && (
   test 767 15 (Nat.add v1 (Nat.mul d1 neg)) (Nat.mul d1 w1) && (
   test 767 15 (Nat.add (Nat.add v0 v1) (Nat.mul (Nat.add d0 d1) neg)) (Nat.add (Nat.mul d0 w1) (Nat.mul d1 w0)) && (
   test 767 8 (Nat.add (Nat.mul (Nat.mul prod z.dl) (Nat.add te ee)) (Nat.mul (Nat.mul 1000000 debit) dt)) (Nat.add (Nat.mul prod (Nat.add (Nat.mul z.ll dt) (Nat.mul z.dl f.t))) (Nat.mul (Nat.mul (Nat.mul (Nat.mul 4000000 1125899906842624) H) H) dt)))))))))))))))))))))))))))))))))))))

def Cleared (z : Strip) (f g : Moments ℝ) (u : ℝ) : Prop :=
  let p : ℝ := (lin u (z.l-1) (z.r-1))
  let x : ℝ := (p+1)
  let te : ℝ := (((z.e : ℝ)*((250000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) : ℝ))*(1^6))
  let tb : ℝ := (((z.a : ℝ)+((1 : ℕ) : ℝ))*((250000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) : ℝ))
  let ee : ℝ := (((z.et : ℝ)*((888178419700125232338905334472656250000000000000000000000000000000 : ℕ) : ℝ))*(1^6))
  let dc : ℝ := ((g.c-f.c)*(z.ec : ℝ))
  let dt : ℝ := (g.t-f.t)
  let off : ℝ := (square u z.k0 z.k1 z.k2)
  let speed : ℝ := (square u z.s0 z.s1 z.s2)
  let debit : ℝ := (square u z.b0 z.b1 z.b2)
  let base0 : ℝ := (((((z.r0 : ℝ)*((888178419700125232338905334472656250000000000000000000000000000000 : ℕ) : ℝ))*((1000 : ℕ) : ℝ))*(1^7))+(p*f.a))
  let d0 : ℝ := (base0-(((p*(z.ea : ℝ))*((888178419700125232338905334472656250000000000000000000000000000000 : ℕ) : ℝ))*(1^6)))
  let v0 : ℝ := (((x*((((((z.r0 : ℝ)*(z.h0 : ℝ))*((888178419700125232338905334472656250000000000000000000000000000000 : ℕ) : ℝ))*((1000 : ℕ) : ℝ))*(1^7))+(p*((f.c*((1125899906842624 : ℕ) : ℝ))+dc))))*((1000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) : ℝ))*(1^7))
  let w0 : ℝ := ((((off*((1000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) : ℝ))*(1^6))+(speed*f.t))*((1000 : ℕ) : ℝ))
  let base1 : ℝ := (((((z.r1 : ℝ)*((888178419700125232338905334472656250000000000000000000000000000000 : ℕ) : ℝ))*((1000 : ℕ) : ℝ))*(1^7))+(p*g.a))
  let d1 : ℝ := (base1-(((p*(z.ea : ℝ))*((888178419700125232338905334472656250000000000000000000000000000000 : ℕ) : ℝ))*(1^6)))
  let v1 : ℝ := (((x*((((((z.r1 : ℝ)*(z.h1 : ℝ))*((888178419700125232338905334472656250000000000000000000000000000000 : ℕ) : ℝ))*((1000 : ℕ) : ℝ))*(1^7))+(p*((g.c*((1125899906842624 : ℕ) : ℝ))+dc))))*((1000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) : ℝ))*(1^7))
  let w1 : ℝ := ((((off*((1000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) : ℝ))*(1^6))+(speed*g.t))*((1000 : ℕ) : ℝ))
  let neg : ℝ := ((speed*(ee+(tb*(1^6))))*((1000 : ℕ) : ℝ))
  let prod : ℝ := (x*(lin u (1000-z.l) (1000-z.r)))
  f.c ≤ g.c ∧
  f.t < g.t ∧
  f.t ≤ (te+ee) ∧
  ((f.t*((Nat.sub z.right z.left) : ℝ))+(dt*((Nat.sub z.nxt z.left) : ℝ))) ≤ ((te+ee)*((Nat.sub z.right z.left) : ℝ)) ∧
  (((p*(z.ea : ℝ))*((888178419700125232338905334472656250000000000000000000000000000000 : ℕ) : ℝ))*(1^6)) < base0 ∧
  (((p*(z.ea : ℝ))*((888178419700125232338905334472656250000000000000000000000000000000 : ℕ) : ℝ))*(1^6)) < base1 ∧
  (v0+(d0*neg)) ≤ (d0*w0) ∧
  (v1+(d1*neg)) ≤ (d1*w1) ∧
  ((v0+v1)+((d0+d1)*neg)) ≤ ((d0*w1)+(d1*w0)) ∧
  (((prod*(z.dl : ℝ))*(te+ee))+((((1000000 : ℕ) : ℝ)*debit)*dt)) ≤ ((prod*(((z.ll : ℝ)*dt)+((z.dl : ℝ)*f.t)))+((((((4000000 : ℕ) : ℝ)*((1125899906842624 : ℕ) : ℝ))*1)*1)*dt))

theorem sound {z : Strip} {F G : Moments ℕ} {f g : Moments ℝ} {u : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hf : Match F u f) (hg : Match G u g)
    (hc : check z F G = true) : Cleared z f g u := by
  unfold check at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨b_a, b_e, b_l, b_r, b_left, b_right, b_nxt, b_r0, b_r1, b_h0, b_h1, b_et, b_ea, b_ec, b_ll, b_dl, b_k0, b_s0, b_b0, b_k1, b_s1, b_b1, b_k2, b_s2, b_b2, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hc
  have h_a := Nat.le_of_ble_eq_true b_a
  have h_e := Nat.le_of_ble_eq_true b_e
  have h_l := Nat.le_of_ble_eq_true b_l
  have h_r := Nat.le_of_ble_eq_true b_r
  have h_left := Nat.le_of_ble_eq_true b_left
  have h_right := Nat.le_of_ble_eq_true b_right
  have h_nxt := Nat.le_of_ble_eq_true b_nxt
  have h_r0 := Nat.le_of_ble_eq_true b_r0
  have h_r1 := Nat.le_of_ble_eq_true b_r1
  have h_h0 := Nat.le_of_ble_eq_true b_h0
  have h_h1 := Nat.le_of_ble_eq_true b_h1
  have h_et := Nat.le_of_ble_eq_true b_et
  have h_ea := Nat.le_of_ble_eq_true b_ea
  have h_ec := Nat.le_of_ble_eq_true b_ec
  have h_ll := Nat.le_of_ble_eq_true b_ll
  have h_dl := Nat.le_of_ble_eq_true b_dl
  have h_k0 := Nat.le_of_ble_eq_true b_k0
  have h_s0 := Nat.le_of_ble_eq_true b_s0
  have h_b0 := Nat.le_of_ble_eq_true b_b0
  have h_k1 := Nat.le_of_ble_eq_true b_k1
  have h_s1 := Nat.le_of_ble_eq_true b_s1
  have h_b1 := Nat.le_of_ble_eq_true b_b1
  have h_k2 := Nat.le_of_ble_eq_true b_k2
  have h_s2 := Nat.le_of_ble_eq_true b_s2
  have h_b2 := Nat.le_of_ble_eq_true b_b2
  have hp := (linear_rep u ((Nat.sub_le _ 1).trans h_l) ((Nat.sub_le _ 1).trans h_r))
  have hx := (Rep.add (d:=1) hp (one u))
  have hte := (Rep.mul (d:=0) (e:=6) (Rep.mul (d:=0) (e:=0) (scalar u h_e) (Rep.ofNat 767 250000000000000000000000000000000000000000000000000000000000000000000000000000 u)) ((one u).pow 6))
  have htb := (Rep.mul (d:=0) (e:=0) (Rep.add (d:=0) (scalar u h_a) (Rep.ofNat 767 1 u)) (Rep.ofNat 767 250000000000000000000000000000000000000000000000000000000000000000000000000000 u))
  have hee := (Rep.mul (d:=0) (e:=6) (Rep.mul (d:=0) (e:=0) (scalar u h_et) (Rep.ofNat 767 888178419700125232338905334472656250000000000000000000000000000000 u)) ((one u).pow 6))
  have le0 := Rep.le (d:=6) hf.c hg.c hu (by decide +kernel) (by decide +kernel) c0
  have sub0 := Rep.sub (d:=6) hg.c hf.c (by decide +kernel) (by decide +kernel) c0
  have hdc := (Rep.mul (d:=6) (e:=0) sub0 (scalar u h_ec))
  have ⟨le1,sub1⟩ := Rep.ltSub (d:=6) hf.t hg.t hu (by decide +kernel) (by decide +kernel) c1
  have hdt := sub1
  have le2 := Rep.le (d:=6) hf.t (Rep.add (d:=6) hte hee) hu (by decide +kernel) (by decide +kernel) c2
  have le3 := Rep.le (d:=6) (Rep.add (d:=6) (Rep.mul (d:=6) (e:=0) hf.t (scalar u ((Nat.sub_le _ z.left).trans h_right))) (Rep.mul (d:=6) (e:=0) hdt (scalar u ((Nat.sub_le _ z.left).trans h_nxt)))) (Rep.mul (d:=6) (e:=0) (Rep.add (d:=6) hte hee) (scalar u ((Nat.sub_le _ z.left).trans h_right))) hu (by decide +kernel) (by decide +kernel) c3
  have hoff := (quadratic_rep u h_k0 h_k1 h_k2)
  have hspeed := (quadratic_rep u h_s0 h_s1 h_s2)
  have hdebit := (quadratic_rep u h_b0 h_b1 h_b2)
  have hbase0 := (Rep.add (d:=7) (Rep.mul (d:=0) (e:=7) (Rep.mul (d:=0) (e:=0) (Rep.mul (d:=0) (e:=0) (scalar u h_r0) (Rep.ofNat 767 888178419700125232338905334472656250000000000000000000000000000000 u)) (Rep.ofNat 767 1000 u)) ((one u).pow 7)) (Rep.mul (d:=1) (e:=6) hp hf.a))
  have ⟨le4,sub4⟩ := Rep.ltSub (d:=7) (Rep.mul (d:=1) (e:=6) (Rep.mul (d:=1) (e:=0) (Rep.mul (d:=1) (e:=0) hp (scalar u h_ea)) (Rep.ofNat 767 888178419700125232338905334472656250000000000000000000000000000000 u)) ((one u).pow 6)) hbase0 hu (by decide +kernel) (by decide +kernel) c4
  have hd0 := sub4
  have hv0 := (Rep.mul (d:=8) (e:=7) (Rep.mul (d:=8) (e:=0) (Rep.mul (d:=1) (e:=7) hx (Rep.add (d:=7) (Rep.mul (d:=0) (e:=7) (Rep.mul (d:=0) (e:=0) (Rep.mul (d:=0) (e:=0) (Rep.mul (d:=0) (e:=0) (scalar u h_r0) (scalar u h_h0)) (Rep.ofNat 767 888178419700125232338905334472656250000000000000000000000000000000 u)) (Rep.ofNat 767 1000 u)) ((one u).pow 7)) (Rep.mul (d:=1) (e:=6) hp (Rep.add (d:=6) (Rep.mul (d:=6) (e:=0) hf.c (Rep.ofNat 767 1125899906842624 u)) hdc)))) (Rep.ofNat 767 1000000000000000000000000000000000000000000000000000000000000000000000000000000000 u)) ((one u).pow 7))
  have hw0 := (Rep.mul (d:=8) (e:=0) (Rep.add (d:=8) (Rep.mul (d:=2) (e:=6) (Rep.mul (d:=2) (e:=0) hoff (Rep.ofNat 767 1000000000000000000000000000000000000000000000000000000000000000000000000000000000 u)) ((one u).pow 6)) (Rep.mul (d:=2) (e:=6) hspeed hf.t)) (Rep.ofNat 767 1000 u))
  have hbase1 := (Rep.add (d:=7) (Rep.mul (d:=0) (e:=7) (Rep.mul (d:=0) (e:=0) (Rep.mul (d:=0) (e:=0) (scalar u h_r1) (Rep.ofNat 767 888178419700125232338905334472656250000000000000000000000000000000 u)) (Rep.ofNat 767 1000 u)) ((one u).pow 7)) (Rep.mul (d:=1) (e:=6) hp hg.a))
  have ⟨le5,sub5⟩ := Rep.ltSub (d:=7) (Rep.mul (d:=1) (e:=6) (Rep.mul (d:=1) (e:=0) (Rep.mul (d:=1) (e:=0) hp (scalar u h_ea)) (Rep.ofNat 767 888178419700125232338905334472656250000000000000000000000000000000 u)) ((one u).pow 6)) hbase1 hu (by decide +kernel) (by decide +kernel) c5
  have hd1 := sub5
  have hv1 := (Rep.mul (d:=8) (e:=7) (Rep.mul (d:=8) (e:=0) (Rep.mul (d:=1) (e:=7) hx (Rep.add (d:=7) (Rep.mul (d:=0) (e:=7) (Rep.mul (d:=0) (e:=0) (Rep.mul (d:=0) (e:=0) (Rep.mul (d:=0) (e:=0) (scalar u h_r1) (scalar u h_h1)) (Rep.ofNat 767 888178419700125232338905334472656250000000000000000000000000000000 u)) (Rep.ofNat 767 1000 u)) ((one u).pow 7)) (Rep.mul (d:=1) (e:=6) hp (Rep.add (d:=6) (Rep.mul (d:=6) (e:=0) hg.c (Rep.ofNat 767 1125899906842624 u)) hdc)))) (Rep.ofNat 767 1000000000000000000000000000000000000000000000000000000000000000000000000000000000 u)) ((one u).pow 7))
  have hw1 := (Rep.mul (d:=8) (e:=0) (Rep.add (d:=8) (Rep.mul (d:=2) (e:=6) (Rep.mul (d:=2) (e:=0) hoff (Rep.ofNat 767 1000000000000000000000000000000000000000000000000000000000000000000000000000000000 u)) ((one u).pow 6)) (Rep.mul (d:=2) (e:=6) hspeed hg.t)) (Rep.ofNat 767 1000 u))
  have hneg := (Rep.mul (d:=8) (e:=0) (Rep.mul (d:=2) (e:=6) hspeed (Rep.add (d:=6) hee (Rep.mul (d:=0) (e:=6) htb ((one u).pow 6)))) (Rep.ofNat 767 1000 u))
  have le6 := Rep.le (d:=15) (Rep.add (d:=15) hv0 (Rep.mul (d:=7) (e:=8) hd0 hneg)) (Rep.mul (d:=7) (e:=8) hd0 hw0) hu (by decide +kernel) (by decide +kernel) c6
  have le7 := Rep.le (d:=15) (Rep.add (d:=15) hv1 (Rep.mul (d:=7) (e:=8) hd1 hneg)) (Rep.mul (d:=7) (e:=8) hd1 hw1) hu (by decide +kernel) (by decide +kernel) c7
  have le8 := Rep.le (d:=15) (Rep.add (d:=15) (Rep.add (d:=15) hv0 hv1) (Rep.mul (d:=7) (e:=8) (Rep.add (d:=7) hd0 hd1) hneg)) (Rep.add (d:=15) (Rep.mul (d:=7) (e:=8) hd0 hw1) (Rep.mul (d:=7) (e:=8) hd1 hw0)) hu (by decide +kernel) (by decide +kernel) c8
  have hprod := (Rep.mul (d:=1) (e:=1) hx (linear_rep u (Nat.sub_le 1000 z.l) (Nat.sub_le 1000 z.r)))
  have le9 := Rep.le (d:=8) (Rep.add (d:=8) (Rep.mul (d:=2) (e:=6) (Rep.mul (d:=2) (e:=0) hprod (scalar u h_dl)) (Rep.add (d:=6) hte hee)) (Rep.mul (d:=2) (e:=6) (Rep.mul (d:=0) (e:=2) (Rep.ofNat 767 1000000 u) hdebit) hdt)) (Rep.add (d:=8) (Rep.mul (d:=2) (e:=6) hprod (Rep.add (d:=6) (Rep.mul (d:=0) (e:=6) (scalar u h_ll) hdt) (Rep.mul (d:=0) (e:=6) (scalar u h_dl) hf.t))) (Rep.mul (d:=2) (e:=6) (Rep.mul (d:=1) (e:=1) (Rep.mul (d:=0) (e:=1) (Rep.mul (d:=0) (e:=0) (Rep.ofNat 767 4000000 u) (Rep.ofNat 767 1125899906842624 u)) (one u)) (one u)) hdt)) hu (by decide +kernel) (by decide +kernel) c9
  exact ⟨le0, le1, le2, le3, le4, le5, le6, le7, le8, le9⟩

end Sharp.Windows.StripDP.Poly
