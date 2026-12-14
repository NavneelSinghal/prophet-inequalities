module

public import ProphetSecretary.Proofs.FO.LargeValid
public import ProphetSecretary.Proofs.FO.LargePack

/-! Connect the explicit lists for the large-clock calculation to the real
inequality for a single rectangle. The checkers only use the finitely many
coordinates in the lists. -/

@[expose] public section
namespace Sharp.FO.Large

def nodeAt (xs : List Node) (i : ℕ) : Node :=
  xs[i]?.getD ⟨0,0,0,0,0,0,0⟩

def faceAt (fs : List Face) (i : ℕ) : Face :=
  fs[i]?.getD ⟨0,0,0⟩

theorem rect_by_list {r : Rect} {B c m : ℕ} (p : Params)
    (fs : List Face) {xs : List Node}
    (hdp : checkDP B c xs = true) (hm : xs.length = m+1)
    (h : otherCheck r B c p m (nodeAt xs) (faceAt fs) = true) : r.Valid := by
  refine rect_valid h hdp hm ?_
  intro i hi
  simp only [nodeAt, List.getElem?_eq_getElem (show i < xs.length by omega), Option.getD_some]

end Sharp.FO.Large
