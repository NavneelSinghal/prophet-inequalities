module

public import ProphetSecretary.Proofs.Games.TrialTangent
public import ProphetSecretary.Proofs.Games.TrialInfinite
public import ProphetSecretary.Proofs.Games.TrialCompare
public import ProphetSecretary.Proofs.Games.TrialRec
public import ProphetSecretary.Proofs.Games.TrialBridge

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Trial
open Flow Next
variable {G : Game} {B K s : ℝ} {S : State} {p f : Field}

variable {R L F : Game} {j : ℕ} {g k u : ℝ → ℝ} {A : State}

theorem continuous_price (h : regular G B) (j : ℕ) (S : State) :
    Continuous (price G j S) := by
  refine (Cut.continuous_v h.1 h.2.1 (plus j S)).comp_continuous
    (f:=fun t : ℝ => max 0 (min 1 t)) (by fun_prop) ?_
  exact fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_fee (h : regular G B) (hg : Continuous g) (S : State) :
    Continuous (fee G g S) := hg.comp (continuous_price h 0 S)

theorem diff_cont (hr : regular R B) (hl : regular L B) (j : ℕ) (S : State) :
    ContinuousOn (diff R L j S) (Icc 0 1) := by
  have hc : Continuous (scale j) := by
    cases j
    · exact continuous_const
    · exact continuous_id
  exact hc.continuousOn.mul ((Cut.continuous_v hr.1 hr.2.1 (plus j S)).sub
    (Cut.continuous_v hl.1 hl.2.1 (plus j S)))

theorem diff_zero (hr : regular R B) (hl : regular L B)
    (cr : Change G R j g) (cl : Change G L j k) (S : State) :
    diff R L j S 0 = 0 := by
  cases j with
  | succ i => simp [diff,scale]
  | zero =>
    have hv : R.subset S 0 = L.subset S 0 := by
      have hh : R.law = L.law := funext fun i =>
        (cr.labels i (Nat.succ_ne_zero _)).trans (cl.labels i (Nat.succ_ne_zero _)).symm
      simp only [Game.subset,cr.active,cl.active,hh,hr.2.1,hl.2.1,zero_mul,
        ENNReal.ofReal_zero,zero_smul]
    simp [diff,continuation,plus,Game.v,hv]

theorem diff_at_one
    (cr : Change G R j g) (cl : Change G L j k)
    (hj : j ∈ G.indices) (hA : (A : Set ℕ) = (G.without j).active) :
    diff R L j A 1 = R.V - L.V := by
  have hp : (plus j A : Set ℕ) = G.active := by
    refine Subset.antisymm (plus_subset hj hA.subset) ?_
    intro i hi
    cases j with
    | zero => exact hA.symm ▸ (show i ∈ (G.without 0).active from ⟨hi,Nat.succ_ne_zero _⟩)
    | succ k =>
      by_cases he : i = k
      · simp [plus,he]
      exact Finset.mem_insert_of_mem (show i ∈ (A : Set ℕ) by
        rw [hA]
        exact ⟨hi,fun hh => he (Nat.succ.inj hh)⟩)
  have he (H : Game) (ha : H.active = G.active) : continuation H (plus j A) 1 = H.V := by
    simp [continuation,Game.v,Game.subset,hp,← ha]
  have hs : scale j 1 = 1 := by cases j <;> rfl
  rw [diff,hs,one_mul,he _ cr.active,he _ cl.active]

theorem v_bound (h : regular G B) (S : State) (hs : s ∈ Ioc 0 1) :
    |continuation G S s| ≤ B + G.J := by
  rw [abs_of_nonneg (vpos h S hs)]
  have he := Game.V_upper (regular_subset h S hs).1
  simp only [show (G.subset S s).bonus = 0 from h.2.1,abs_zero,add_zero] at he
  exact he.trans (add_le_add le_rfl (mul_le_of_le_one_left h.1.2.1 hs.2))

theorem diff_bound (hr : regular R B) (hl : regular L B) (j : ℕ)
    (S : State) (hs : s ∈ Ioc 0 1) : |diff R L j S s| ≤ (B+R.J)+(B+L.J) := by
  have hs' : scale j s ≤ 1 := by cases j with
    | zero => exact le_rfl
    | succ => exact hs.2
  rw [diff,abs_mul,abs_of_nonneg (scale_nonneg j hs.1.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs').trans
    ((abs_sub _ _).trans (add_le_add (v_bound hr _ hs) (v_bound hl _ hs)))


theorem diff_deriv (_h : regular G B) (hr : regular R B) (hl : regular L B)
    (cr : Change G R j g) (cl : Change G L j k)
    (hj : j ∈ G.indices) (hS : (S : Set ℕ) ⊆ (G.without j).active)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (diff R L j S) (adjusted R j S s - adjusted L j S s) s := by
  have hd (H : Game) (hh : regular H B) (ha : H.active = G.active) :=
    adjusted_deriv hh (show j ∈ H.indices by simpa [Game.indices,ha] using hj)
      (S:=S) (by simpa [Game.without,ha] using hS) hs
  unfold diff
  simpa only [mul_sub] using (hd R hr cr.active).fun_sub (hd L hl cl.active)

theorem upper (h : regular G B) (hr : regular R B) (hl : regular L B)
    (hf : regular F B) (hfa : F.active = G.active)
    (cr : Change G R j g) (cl : Change G L j k) (hj : j ∈ G.indices)
    (hA : (A : Set ℕ) = (G.without j).active)
    (hu : Continuous u) (hu' : ∀ x ≥ 0, |u x| ≤ K)
    (he : ∀ S t, fee R g S t - fee L k S t = fee F u S t) :
    R.V - L.V ≤ pay G R F j u := by
  let M := max K ((B+R.J)+(B+L.J))
  have hs : (A : Set ℕ) ⊆ G.active :=
    fun i hi => (show i ∈ (G.without j).active by rwa [← hA]).1
  have hp := fun S => (continuous_price hr j S).measurable
  have hc := continuous_fee hf hu
  rw [← value_eq_pay h hr hf cr.active hfa hA hu,← diff_at_one cr cl hj hA]
  refine Trial.compare (K:=M) (p:=price R j) (f:=fee F u) h hs ?_ ?_ 1 ⟨zero_lt_one,le_rfl⟩
  · intro S hS s hst
    have hsub : (S : Set ℕ) ⊆ (G.without j).active := by rw [← hA]; exact hS
    have hd (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) := diff_deriv h hr hl cr cl hj hsub ht
    have ht := step_bound h (S:=S) (fun _ hi => hs (hS hi)) hst hp
      (fun T => (hc T).continuousOn) (diff_cont hr hl j) (diff_zero hr hl cr cl S) hd
      (fun t ht => by rw [← he]; exact upper_derivative h hr hl cr cl hj hsub ht)
    exact ⟨ht.1,(diff_bound hr hl j S hst).trans (le_max_right _ _),ht.2⟩
  · intro S hS s hst
    have hh (T : State) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |fee F u T t| ≤ K := by
      rw [fee_at F u T ht]
      have ht' := Game.wait_le_V (Game.bounded_subset hf.1 (T:Set ℕ) ht)
      rw [show (F.subset T t).bonus = 0 from hf.2.1,add_zero] at ht'
      exact hu' _ ((mul_nonneg ht.1 hf.1.2.1).trans ht')
    have hv := step_eq h (S:=S) (fun _ hi => hs (hS hi)) hst hp
      (fun T => (hc T).measurable) hh
    exact ⟨hv.1,hv.2.1.trans (le_max_left _ _),hv.2.2.ge⟩


theorem pay_scale (G R F : Game) (j : ℕ) (g : ℝ → ℝ) (a : ℝ) :
    pay G R F j (fun x => a * g x) = a * pay G R F j g := by
  unfold pay
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  split <;> simp

/-- Linearize the max at the price of the upper game. Swapping the two
games keeps the sampling measure fixed throughout the comparison. -/
theorem finite_bound : FiniteBound := by
  intro G F B j g K h hf ha hj ch hg hk
  have he : (G.without j).active.Finite := ha.subset (fun _ hi => hi.1)
  have hA := he.coe_toFinset
  refine ⟨?_,upper h hf h hf ch.active ch (unchanged G j) hj hA hg hk
    (by intros; simp [fee])⟩
  have hu := upper h h hf hf ch.active (unchanged G j) ch hj hA
    (u:=fun x => (-1:ℝ)*g x) (continuous_const.mul hg)
    (K:=K) (fun x hx => by simpa using hk x hx) (by intros; simp [fee])
  rw [pay_scale] at hu
  linarith

end Sharp.PS.Trial
