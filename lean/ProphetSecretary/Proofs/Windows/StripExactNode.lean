module

public import ProphetSecretary.Proofs.Windows.StripExactPiece
public import ProphetSecretary.Proofs.Windows.StripExactTrans

/-! Composition of the contiguous rational pieces at one polygon node.
The conclusion is an upper bound on the actual profile, under the
previous upper polygon, rate and sample estimates. -/
@[expose] public section
open Real Set
namespace Sharp.Windows.Strip.Exact

def trans : Trans := ⟨logOK,expOK,fun h => log_sound h,fun h => exp_sound h⟩

namespace Node
variable (n : Node)

def scan (d : ℚ) : Point → List (Point × Support) → Bool
  | l, [] => decide (l.r = 1 ∧ l.w n ≤ d)
  | l, (h,s) :: tail =>
    decide (l.r ≤ h.r ∧ h.r ≤ 1) && h.ok n trans &&
    s.ok trans n l h && scan d h tail

def check (d : ℚ) (p : Point) (pieces : List (Point × Support)) : Bool :=
  n.shapeOK && n.meanOK && decide (p.r = n.y ∧ d ≤ 1) && p.ok n trans &&
    n.scan d p pieces

variable {n} {G : ℝ} {U Uc : Fn} {d : ℚ} {p : Point} {pieces : List (Point × Support)}

theorem scan_sound (hs : n.Shape) (he : n.Samples G U Uc)
    (hp : p.Valid n) (hy : (n.y:ℝ) ≤ p.r) (h : n.scan d p pieces = true) :
    Potential.P n.y n.k n.H n.A 1 ≤ (d:ℝ) ∧
    ∀ r ∈ Ioc (p.r:ℝ) 1, Potential.Safe n.y n.b n.k n.H n.A (Profile.gap G n.y U Uc) r := by
  induction pieces generalizing p with
  | nil =>
    simp only [scan,decide_eq_true_eq] at h
    have hu := hp.upper.trans (Rat.cast_le.mpr h.2)
    rw [P,h.1,Rat.cast_one] at hu
    refine ⟨hu,?_⟩
    intro r hr
    rw [h.1,Rat.cast_one,Ioc_self] at hr
    exact False.elim hr
  | cons pair tail ih =>
    obtain ⟨q,s⟩ := pair
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h₁,h₂⟩,hq⟩,hw⟩,hc⟩ := h
    have h₁' : (p.r:ℝ) ≤ q.r := Rat.cast_le.mpr h₁
    have h₂' : (q.r:ℝ) ≤ 1 := by exact_mod_cast h₂
    have hv := Point.sound hs hq
    have ht := ih hv (hy.trans h₁') hc
    refine ⟨ht.1,?_⟩
    intro r hr
    rcases le_or_gt r (q.r:ℝ) with h'|h'
    · exact Support.sound hs he hy h₂' ⟨hr.1.le,h'⟩ hp hv hw
    · exact ht.2 r ⟨h',hr.2⟩

theorem check_sound {m : ℕ} {a : System m} (ha : Profile.Upper a U Uc)
    (hy : (n.y:ℝ) ∈ Ioo (0:ℝ) 1)
    (hb : (n.b:ℝ) ≤ Profile.rate a.g n.y U) (he : n.Samples a.g U Uc)
    (hc : n.check d p pieces = true) :
    a.F n.y ≤ a.g/(1-a.g*(d:ℝ)) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hs,hm⟩,heq,hd⟩,hp⟩,hf⟩ := hc
  have shape := shape_sound hs
  have hs' := scan_sound shape he (Point.sound shape hp) (by rw [heq]) hf
  rw [heq] at hs'
  exact update ha hy shape hb (mean_sound he hm) hs'.2 hs'.1 (by exact_mod_cast hd)

end Node
end Sharp.Windows.Strip.Exact
