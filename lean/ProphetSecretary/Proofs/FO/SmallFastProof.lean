module

public import ProphetSecretary.Proofs.FO.SmallFastDefs

@[expose] public section

namespace Sharp.FO.Small

def tableCheck (i : ℕ) : Bool :=
  fastExpLo i == expLo i && fastExpHi i == expHi i && fastRowR i == rowR i &&
  fastMassLo i == massLo i && fastMassHi i == massHi i && fastTHi i == tHi i

/-- Check all 4096 cells in batches of 128, then the right endpoint. -/
private theorem rows0 : verify tableCheck 7 0 := by decide +kernel
private theorem rows1 : verify tableCheck 7 128 := by decide +kernel
private theorem rows2 : verify tableCheck 7 256 := by decide +kernel
private theorem rows3 : verify tableCheck 7 384 := by decide +kernel
private theorem rows4 : verify tableCheck 7 512 := by decide +kernel
private theorem rows5 : verify tableCheck 7 640 := by decide +kernel
private theorem rows6 : verify tableCheck 7 768 := by decide +kernel
private theorem rows7 : verify tableCheck 7 896 := by decide +kernel
private theorem rows8 : verify tableCheck 7 1024 := by decide +kernel
private theorem rows9 : verify tableCheck 7 1152 := by decide +kernel
private theorem rows10 : verify tableCheck 7 1280 := by decide +kernel
private theorem rows11 : verify tableCheck 7 1408 := by decide +kernel
private theorem rows12 : verify tableCheck 7 1536 := by decide +kernel
private theorem rows13 : verify tableCheck 7 1664 := by decide +kernel
private theorem rows14 : verify tableCheck 7 1792 := by decide +kernel
private theorem rows15 : verify tableCheck 7 1920 := by decide +kernel
private theorem rows16 : verify tableCheck 7 2048 := by decide +kernel
private theorem rows17 : verify tableCheck 7 2176 := by decide +kernel
private theorem rows18 : verify tableCheck 7 2304 := by decide +kernel
private theorem rows19 : verify tableCheck 7 2432 := by decide +kernel
private theorem rows20 : verify tableCheck 7 2560 := by decide +kernel
private theorem rows21 : verify tableCheck 7 2688 := by decide +kernel
private theorem rows22 : verify tableCheck 7 2816 := by decide +kernel
private theorem rows23 : verify tableCheck 7 2944 := by decide +kernel
private theorem rows24 : verify tableCheck 7 3072 := by decide +kernel
private theorem rows25 : verify tableCheck 7 3200 := by decide +kernel
private theorem rows26 : verify tableCheck 7 3328 := by decide +kernel
private theorem rows27 : verify tableCheck 7 3456 := by decide +kernel
private theorem rows28 : verify tableCheck 7 3584 := by decide +kernel
private theorem rows29 : verify tableCheck 7 3712 := by decide +kernel
private theorem rows30 : verify tableCheck 7 3840 := by decide +kernel
private theorem rows31 : verify tableCheck 7 3968 := by decide +kernel

theorem table_checked : ∀ i ≤ last, tableCheck i = true := by
  apply verify_nodes
  · exact (verify_more (verify_more (verify_more (verify_more (verify_more rows0 rows1) (verify_more rows2 rows3)) (verify_more (verify_more rows4 rows5) (verify_more rows6 rows7))) (verify_more (verify_more (verify_more rows8 rows9) (verify_more rows10 rows11)) (verify_more (verify_more rows12 rows13) (verify_more rows14 rows15)))) (verify_more (verify_more (verify_more (verify_more rows16 rows17) (verify_more rows18 rows19)) (verify_more (verify_more rows20 rows21) (verify_more rows22 rows23))) (verify_more (verify_more (verify_more rows24 rows25) (verify_more rows26 rows27)) (verify_more (verify_more rows28 rows29) (verify_more rows30 rows31)))))
  · decide +kernel

end Sharp.FO.Small
