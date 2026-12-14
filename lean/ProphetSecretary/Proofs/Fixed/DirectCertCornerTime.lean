module

public import ProphetSecretary.Proofs.Fixed.CertPrice
public import ProphetSecretary.Proofs.Fixed.CertArithmetic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Midpoint tables for the direct integral. Each time is represented
exactly. The weight, pending price and spent price depend only on time
and rank and are shared by all marks in the row. -/

@[expose] public section
namespace Sharp.Fixed.Cert.Direct
open IID.Middle DirectCheck

structure Witness where
  m : ℕ
  n : ℕ

namespace Table

def cp : Q := Q.exact (72263539*10^32)
theorem cp_holds : cp.Holds Rank.cplus := by
  simp only [cp,Q.Holds,Q.exact]
  norm_num [Q.val,Q.scale,Rank.cplus]

def step (m : ℕ) : ℤ := Q.scale/(2*m)
def stamp (m i : ℕ) : ℤ := (2*i+1)*step m
def atRank (l : ℤ) (n j : ℕ) := (Q.nat j).mul ((Q.exact l).byNat n)
def wt (ρ : Q) (t : ℤ) := ρ.neg.mul (Q.exact (Q.scale-t))

structure Slot where
  u : Q
  v : Q
  p : Q
  q : Q

def slot (l a : ℤ) (ρ : Q) (t : ℤ) : Slot :=
  let w := (wt ρ t).ex
  ⟨uBox l a t,vBox l a t,w.mul (Q.exact t),w.mul (Q.exact (Q.scale-t))⟩

def good (l a : ℤ) (ρ : Q) (t : ℤ) :=
  uOK l a t && vOK l a t && (wt ρ t).expOK

def clip (a : Q) : Q := ⟨max a.lo 0,max a.hi 0⟩

def sample (x : ℤ) (z : Slot) : ℤ :=
  ((z.p.mul (clip (z.u.sub (Q.exact x)))).add (z.q.mul (clip (z.v.sub (Q.exact x))))).lo

def times (l a : ℤ) (ρ : Q) (m : ℕ) :=
  (List.range m).map (fun i => slot l a ρ (stamp m i))

def timeOK (l a : ℤ) (ρ : Q) (m : ℕ) :=
  ρ.neg.expOK && (List.range m).all (fun i => good l a ρ (stamp m i))

def correctionTerm (ρ : Q) := cp.mul ((Q.exact Q.scale).sub ρ.neg.ex)

def atMark (m : ℕ) (rows : List Slot) (extra : Q) (x : ℤ) : ℤ :=
  (((Q.exact ((rows.map (sample x)).sum)).byNat m).add (extra.mul (Q.exact x))).lo

variable {l a t : ℤ} {ρ : Q} {r : ℝ} {m n : ℕ}

theorem stamp_eq (hm : 0 < m) (he : 2*(m:ℤ)*step m = Q.scale) (i : ℕ) :
    Q.val (stamp m i) = mid m i := by
  have hh : 2*(m:ℝ)*(step m:ℝ) = Q.scale := by exact_mod_cast he
  unfold stamp Q.val mid node
  push_cast
  have := Q.scale_pos
  field_simp
  rw [← hh]
  ring

theorem atRank_holds (l : ℤ) (hn : 0 < n) (j : ℕ) :
    (atRank l n j).Holds (node (Q.val l) n j) :=
  (Q.nat_holds j).mul ((Q.exact_holds l).byNat n hn)

private theorem clip_holds {q : Q} {x : ℝ} (h : q.Holds x) : (clip q).Holds (pos x) := by
  simp only [clip,Q.Holds,Q.val_max,Q.val_zero,pos]
  exact ⟨max_le_max h.1 le_rfl,max_le_max h.2 le_rfl⟩

private theorem sample_le (hr : ρ.Holds r) (ht : good l a ρ t = true) (x : ℤ) :
    Q.val (sample x (slot l a ρ t)) ≤ Rank.integrand (Q.val l) (Q.val a) r (Q.val x) (Q.val t) := by
  simp only [good,Bool.and_eq_true] at ht
  have h := Q.exact_holds (Q.scale-t)
  rw [val_sub,Q.val_scale] at h
  have hw := (hr.neg.mul h).ex ht.2
  have hu := clip_holds ((uBox_sound ht.1.1).sub (Q.exact_holds x))
  have hv := clip_holds ((vBox_sound ht.1.2).sub (Q.exact_holds x))
  have hi := (((hw.mul (Q.exact_holds t)).mul hu).add ((hw.mul h).mul hv)).1
  rw [Rank.integrand,mul_add,← mul_assoc,← mul_assoc]
  exact hi

private theorem sum_bound {a : ℕ → ℤ} {b : ℕ → ℝ} (m : ℕ)
    (h : ∀ i < m, Q.val (a i) ≤ b i) :
    Q.val (((List.range m).map a).sum) ≤ ∑ i ∈ Finset.range m, b i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Finset.sum_range_succ,Q.val_add]
    simpa only [List.map_singleton,List.sum_singleton] using
      add_le_add (ih (fun i hi => h i (by omega))) (h m (Nat.lt_succ_self _))

theorem time_le (hm : 0 < m) (he : 2*(m:ℤ)*step m = Q.scale)
    (hr : ρ.Holds r) (ht : timeOK l a ρ m = true) (x : ℤ) :
    Q.val (atMark m (times l a ρ m) (correctionTerm ρ) x) ≤
      timeValue (Q.val l) (Q.val a) r (Q.val x) m := by
  obtain ⟨hc,hs⟩ := Bool.and_eq_true_iff.mp ht
  have h₁ := Q.exact_holds Q.scale
  rw [Q.val_scale] at h₁
  have hx := (cp_holds.mul (h₁.sub (hr.neg.ex hc))).mul (Q.exact_holds x)
  refine (((Q.exact_holds (((times l a ρ m).map (sample x)).sum)).byNat m hm).add hx).1.trans
    (add_le_add ?_ le_rfl)
  unfold times
  rw [List.map_map]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_bound
  intro i hi
  rw [← stamp_eq hm he i]
  exact sample_le hr (List.all_eq_true.mp hs i (List.mem_range.mpr hi)) x

end Table
end Sharp.Fixed.Cert.Direct
