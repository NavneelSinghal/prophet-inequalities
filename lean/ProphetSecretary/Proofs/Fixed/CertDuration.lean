module

public import ProphetSecretary.Proofs.Fixed.CertPrice
import Mathlib.Tactic.Linarith

@[expose] public section
open Real Set
namespace Sharp.Fixed.Cert
open IID.Middle DirectCheck CheckMoment
variable {l a x s r h : ℤ}


/-! Validate inversion witnesses from the lower and upper price tests
in fixed/prelude.hpp, lines 103–106. A saturated time of one always
bounds a duration from above. -/

def pendingLo (l a x s : ℤ) := uOK l a s && decide ((uBox l a s).hi ≤ x)
def spentLo (l a x s : ℤ) := vOK l a s && decide ((vBox l a s).hi ≤ x)
def pendingHi (l a x s : ℤ) :=
  decide (s = Q.scale) || (uOK l a s && decide (x ≤ (uBox l a s).lo))
def spentHi (l a x s : ℤ) :=
  decide (s = Q.scale) || (vOK l a s && decide (x ≤ (vBox l a s).lo))

theorem pendingLo_sound (hc : pendingLo l a x s = true) :
    (affine (Q.val l) (Q.val a)).U (Q.val s) ≤ Q.val x := by
  simp only [pendingLo,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact (uBox_sound hc.1).2.trans (Q.val_le.mpr hc.2)

theorem spentLo_sound (hc : spentLo l a x s = true) :
    (affine (Q.val l) (Q.val a)).v (Q.val s) ≤ Q.val x := by
  simp only [spentLo,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact (vBox_sound hc.1).2.trans (Q.val_le.mpr hc.2)

theorem pendingHi_sound (hc : pendingHi l a x s = true) :
    Q.val s = 1 ∨ Q.val x ≤ (affine (Q.val l) (Q.val a)).U (Q.val s) := by
  simp only [pendingHi,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with rfl|hc
  · exact Or.inl Q.val_scale
  exact Or.inr ((Q.val_le.mpr hc.2).trans (uBox_sound hc.1).1)

theorem spentHi_sound (hc : spentHi l a x s = true) :
    Q.val s = 1 ∨ Q.val x ≤ (affine (Q.val l) (Q.val a)).v (Q.val s) := by
  simp only [spentHi,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with rfl|hc
  · exact Or.inl Q.val_scale
  exact Or.inr ((Q.val_le.mpr hc.2).trans (vBox_sound hc.1).1)

def ordered (r h : ℤ) := decide (0 ≤ r ∧ r ≤ h ∧ h ≤ Q.scale)

theorem ordered_sound (hc : ordered r h = true) :
    Q.val r ∈ Loss.unit ∧ Q.val h ∈ Icc (Q.val r) 1 := by
  simp only [ordered,decide_eq_true_eq] at hc
  have h₀ := Q.val_le.mpr hc.1
  have h₁ := Q.val_le.mpr hc.2.1
  have h₂ := Q.val_le.mpr hc.2.2
  rw [Q.val_zero] at h₀
  rw [Q.val_scale] at h₂
  exact ⟨⟨h₀,h₁.trans h₂⟩,h₁,h₂⟩

def below (l a x r h : ℤ) : Bool :=
  ordered r h && pendingLo l a x r && spentLo l a x h

def above (l a x r h : ℤ) : Bool :=
  ordered r h && pendingHi l a x r && spentHi l a x h

theorem below_sound (hc : below l a x r h = true) :
    Below (Q.val l) (Q.val a) (Q.val x) (Q.val r) (Q.val h) := by
  simp only [below,Bool.and_eq_true] at hc
  obtain ⟨hr,hh⟩ := ordered_sound hc.1.1
  exact ⟨hr,hh,pendingLo_sound hc.1.2,spentLo_sound hc.2⟩

theorem above_sound (hc : above l a x r h = true) :
    Above (Q.val l) (Q.val a) (Q.val x) (Q.val r) (Q.val h) := by
  simp only [above,Bool.and_eq_true] at hc
  obtain ⟨hr,hh⟩ := ordered_sound hc.1.1
  exact ⟨hr,hh,pendingHi_sound hc.1.2,spentHi_sound hc.2⟩

def bracket (l a : ℤ) (n : Node) : Bool :=
  ordered n.ru n.ru' && ordered n.hu n.hu' &&
  pendingLo l a n.y n.ru && pendingHi l a n.y n.ru' &&
  spentLo l a n.y n.hu && spentHi l a n.y n.hu'

theorem bracket_sound {n : Node} (hc : bracket l a n = true) :
    n.bracket.Valid (Q.val l) (Q.val a) (Q.val n.y) := by
  simp only [bracket,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hu,hv⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := hc
  obtain ⟨hr,hr'⟩ := ordered_sound hu
  obtain ⟨hh,hh'⟩ := ordered_sound hv
  exact ⟨hr,hr',hh,hh',pendingLo_sound h₁,pendingHi_sound h₂,spentLo_sound h₃,spentHi_sound h₄⟩

end Sharp.Fixed.Cert
