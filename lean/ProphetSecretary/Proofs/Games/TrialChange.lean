module

public import ProphetSecretary.Proofs.Games.TrialField
public import ProphetSecretary.Proofs.Games.FlowEquation

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow Next
variable {G : Game} {B K s : ℝ} {S : State} {p f : Field}

/-- Only one source changes its distribution. The change in its integrated
positive part is evaluated at the rejection price in the changed game. -/
structure Change (G R : Game) (j : ℕ) (g : ℝ → ℝ) : Prop where
  active : R.active = G.active
  running : R.J = G.J
  labels : ∀ i, i+1 ≠ j → R.law i = G.law i
  stream : j ≠ 0 → R.ν = G.ν
  shift : ∀ v ≥ 0, gain (R.marks j) v = gain (G.marks j) v + g v

theorem unchanged (G : Game) (j : ℕ) : Change G G j (fun _ => 0) :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => (add_zero _).symm⟩

variable {R L : Game} {j : ℕ} {g k : ℝ → ℝ}

theorem plus_subset (hj : j ∈ G.indices) (hS : (S : Set ℕ) ⊆ (G.without j).active) :
    (plus j S : Set ℕ) ⊆ G.active := by
  cases j with
  | zero => exact fun _ hi => (hS hi).1
  | succ i =>
    have hi : i ∈ G.active := by simpa [Game.indices] using hj
    simpa [plus] using insert_subset hi (show (S : Set ℕ) ⊆ G.active from fun _ hk => (hS hk).1)

theorem erased_plus (i : ℕ) (hne : i+1 ≠ j) (S : State) :
    (plus j S).erase i = plus j (S.erase i) := by
  cases j with
  | zero => rfl
  | succ k =>
    have h : i ≠ k := fun he => hne (congrArg Nat.succ he)
    exact Finset.erase_insert_of_ne h.symm

def adjusted (R : Game) (j : ℕ) : Field := fun S t =>
  (if j = 0 then 0 else continuation R (plus j S) t) + scale j t * income R (plus j S) t

theorem adjusted_deriv (h : regular G B) (hj : j ∈ G.indices)
    (hS : (S : Set ℕ) ⊆ (G.without j).active) (ht : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => scale j t * continuation G (plus j S) t) (adjusted G j S s) s := by
  have hh := plus_subset hj hS
  have hd := hasDerivAt_income h hh (first_equation G B h _ hh) ht
  cases j with
  | zero => simpa [adjusted,scale] using hd
  | succ i => simpa [adjusted,scale] using (hasDerivAt_id' s).fun_mul hd

def totalGain (μ : Law) (v : ℝ) := gain μ v + μ.real univ*v

theorem vpos (hr : regular R B) (S : State) (hs : s ∈ Ioc 0 1) :
    0 ≤ continuation R S s := by
  have h := regular_subset hr S hs
  have he := Game.wait_le_V h.1
  rw [h.2.1,add_zero] at he
  exact h.1.2.1.trans he

theorem label_rate (h : regular G B) (ch : Change G R j g)
    (hS : (S : Set ℕ) ⊆ (G.without j).active) (s : ℝ) :
    (∑ i ∈ S, (gain (R.law i) (continuation R ((plus j S).erase i) s)
      + continuation R ((plus j S).erase i) s - continuation R (plus j S) s) / s) =
      (∑ i ∈ S, totalGain (G.law i) (continuation R (plus j (S.erase i)) s)/s) -
        S.card/s * continuation R (plus j S) s := by
  have he (i : ℕ) (hi : i ∈ S) : (G.law i).real univ = 1 := by
    have := (h.1.2.2.1 i (hS hi).1).1.1
    simp [Measure.real]
  have hc : S.card/s * continuation R (plus j S) s =
      ∑ _i ∈ S, continuation R (plus j S) s / s := by
    rw [Finset.sum_const,nsmul_eq_mul]; ring
  rw [hc,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne := (hS hi).2
  rw [ch.labels i hne,erased_plus i hne,totalGain,he i hi,one_mul,sub_div]


theorem equivalent_V (ha : R.active = G.active) (hj : R.J = G.J) (hb : R.bonus = G.bonus)
    (hn : R.ν = G.ν) (hl : ∀ i ∈ G.active, R.law i = G.law i) : R.V = G.V := by
  have hs : R.sample = G.sample := by
    unfold Game.sample
    rw [ha,hn]
    congr 2
    funext i
    by_cases hi : i ∈ G.active
    · simp [hi,hl i hi]
    · simp [hi]
  have hp : R.play = G.play := by funext r z; simp [Game.play,Game.events,ha]
  simp only [Game.V,Game.Legal,Game.value,hp,Game.score,Game.events,ha,hs,hb,hj]

theorem same_after (h : regular G B) (hr : regular R B) {i : ℕ} (ch : Change G R (i+1) g)
    (hS : (S : Set ℕ) ⊆ (G.without (i+1)).active) (s : ℝ) :
    continuation R S s = continuation G S s := by
  refine equivalent_V (by simp [Game.subset,ch.active]) (by simp [Game.subset,ch.running])
    (hr.2.1.trans h.2.1.symm) (by simp [Game.subset,ch.stream (Nat.succ_ne_zero i)]) ?_
  exact fun k hk => ch.labels k (hS hk.2).2

def base (G : Game) (j : ℕ) (S : State) (s : ℝ) :=
  if j = 0 then 0 else gain (G.marks j) (continuation G S s) + continuation G S s

theorem adjusted_eq (h : regular G B) (hr : regular R B) (ch : Change G R j g)
    (hj : j ∈ G.indices) (hS : (S : Set ℕ) ⊆ (G.without j).active)
    (hs : s ∈ Ioc 0 1) :
    adjusted R j S s + (G.ν.real univ + S.card/s)*(scale j s * continuation R (plus j S) s) =
      fee R g S s + base G j S s + scale j s * G.J +
      scale j s * totalGain G.ν (continuation R (plus j S) s) +
      scale j s * (∑ i ∈ S, totalGain (G.law i) (continuation R (plus j (S.erase i)) s)/s) := by
  have he := label_rate h ch hS s
  have hm := ch.shift _ (vpos hr S hs)
  rw [adjusted,income,ch.running,fee_at _ _ _ ⟨hs.1.le,hs.2⟩]
  cases j with
  | zero =>
    change gain R.ν _ = gain G.ν _ + _ at hm
    simp only [scale,plus,base,ite_true,one_mul] at he ⊢
    rw [he,hm,totalGain]; ring
  | succ i =>
    have hi : i ∉ S := fun hi => (hS hi).2 rfl
    have hafter := same_after h hr ch hS s
    change gain (R.law i) _ = gain (G.law i) _ + _ at hm
    simp only [scale,plus,base,Game.marks,Nat.succ_ne_zero,ite_false] at he ⊢
    rw [ch.stream (Nat.succ_ne_zero _),Finset.sum_insert hi,Finset.erase_insert hi,he,hm,
      totalGain,hafter]
    have hn := hs.1.ne'
    generalize (∑ k ∈ S, totalGain (G.law k) (continuation R (insert i (S.erase k)) s)/s) = X
    field_simp
    ring

end Sharp.PS.Trial
