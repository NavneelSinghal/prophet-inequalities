module

public import ProphetSecretary.Proofs.Prices.Domain

/-! Bisect the widest weighted coordinate, resolving ties in the order
w, d, g, h, t. Both halves include the midpoint. -/

@[expose] public section
namespace Sharp.Prices.Cert

def Box.split (b : Box) : Box × Box :=
  let wt := b.F-b.t
  let wh := 2*(b.H-b.h)
  let wg := 4*(b.G-b.g)
  let wd := 8*(b.D-b.d)
  let ww := 6*(b.W-b.w)
  let ht := max wh wt
  let gt := max wg ht
  if max wd gt ≤ ww then
    let m := (b.w+b.W)/2
    ({b with W := m}, {b with w := m})
  else if gt ≤ wd then
    let m := (b.d+b.D)/2
    ({b with D := m}, {b with d := m})
  else if ht ≤ wg then
    let m := (b.g+b.G)/2
    ({b with G := m}, {b with g := m})
  else if wt ≤ wh then
    let m := (b.h+b.H)/2
    ({b with H := m}, {b with h := m})
  else
    let m := (b.t+b.F)/2
    ({b with F := m}, {b with t := m})

theorem Box.Contains.split {b : Box} {u : Data} (hb : b.Contains u) :
    b.split.1.Contains u ∨ b.split.2.Contains u := by
  unfold Box.split
  dsimp only
  split_ifs
  · have hw : b.w ≤ b.W := val_le.mp (hb.w.1.trans hb.w.2)
    have hm : (b.w+b.W)/2 ≤ Wmax := le_trans (by omega) hb.cap
    rcases le_total u.w (val ((b.w+b.W)/2)) with hl|hr
    · exact .inl ⟨hm,hb.theta,⟨hb.w.1,hl⟩,hb.d,hb.g,hb.h,hb.t⟩
    · exact .inr ⟨hb.cap,hb.theta,⟨hr,hb.w.2⟩,hb.d,hb.g,hb.h,hb.t⟩
  · rcases le_total u.d (val ((b.d+b.D)/2)) with hl|hr
    · exact .inl ⟨hb.cap,hb.theta,hb.w,⟨hb.d.1,hl⟩,hb.g,hb.h,hb.t⟩
    · exact .inr ⟨hb.cap,hb.theta,hb.w,⟨hr,hb.d.2⟩,hb.g,hb.h,hb.t⟩
  · rcases le_total (u.a-u.d) (val ((b.g+b.G)/2)) with hl|hr
    · exact .inl ⟨hb.cap,hb.theta,hb.w,hb.d,⟨hb.g.1,hl⟩,hb.h,hb.t⟩
    · exact .inr ⟨hb.cap,hb.theta,hb.w,hb.d,⟨hr,hb.g.2⟩,hb.h,hb.t⟩
  · rcases le_total (u.b-u.a) (val ((b.h+b.H)/2)) with hl|hr
    · exact .inl ⟨hb.cap,hb.theta,hb.w,hb.d,hb.g,⟨hb.h.1,hl⟩,hb.t⟩
    · exact .inr ⟨hb.cap,hb.theta,hb.w,hb.d,hb.g,⟨hr,hb.h.2⟩,hb.t⟩
  · have ht : b.t ≤ b.F := val_le.mp (hb.t.1.trans hb.t.2)
    have hm : (b.t+b.F)/2 ≤ S := le_trans (by omega) hb.theta
    rcases le_total u.θ (val ((b.t+b.F)/2)) with hl|hr
    · exact .inl ⟨hb.cap,hm,hb.w,hb.d,hb.g,hb.h,⟨hb.t.1,hl⟩⟩
    · exact .inr ⟨hb.cap,hb.theta,hb.w,hb.d,hb.g,hb.h,⟨hr,hb.t.2⟩⟩

end Sharp.Prices.Cert
