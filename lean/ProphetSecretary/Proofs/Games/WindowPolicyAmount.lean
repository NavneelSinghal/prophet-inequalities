module

public import ProphetSecretary.Proofs.Games.WindowPolicyShare
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Window
open Game Windows
variable {n : ℕ} {A : Windows.System n} {G : Game} {B : ℝ} {a : Fin n ↪ ℕ}

/-! Each maximizing sample has a winning label by priority. The
window test selects a label exactly when its clock is the first
eligible one, except on the null set of ties. -/

variable {w : Sample}

theorem amounts_nonneg (h : G.bounded B) :
    ∀ᵐ w ∂G.sample, ∀ e ∈ G.events w, 0 ≤ amount e :=
  amounts_ae h (p := fun x => 0 ≤ x) le_rfl (fun i hi => (h.2.2.1 i hi).1.2.1)
    (h.2.2.2.1.mono fun _ hx => hx.1)

theorem winning_label (a : Fin n ↪ ℕ) (hn : 0 < n) (w : Sample) :
    ∃ i, w ∈ winner a i ∧ ∀ j, (w.1 (a j)).2 ≤ (w.1 (a i)).2 := by
  let v (j : Fin n) := (w.1 (a j)).2
  have hn' : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ v hn'
  let D := Finset.univ.filter (fun j => v j = v k)
  have he : D.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  let i := D.min' he
  have hi : v i = v k := (Finset.mem_filter.mp (D.min'_mem he)).2
  have hu (j : Fin n) : v j ≤ v i := (hk j (Finset.mem_univ _)).trans_eq hi.symm
  refine ⟨i,?_,hu⟩
  intro j _
  refine ⟨mem_univ _,?_⟩
  change v j ∈ Key.rival i j (v i)
  unfold Key.rival
  split
  · rename_i hji
    exact (hu j).lt_of_ne fun hj => hji.not_ge
      (D.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.trans hi⟩))
  exact hu j

theorem winner_bound (h : G.bounded B) (hr : Clocks.Realizes G A.X a) (ha : A.base) :
    (∫ w, G.M w ∂G.sample) ≤ ∑ i, ∫ w, share a i (winner a i) w ∂G.sample := by
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := share_int h hr i (winner_meas a i)
  rw [← integral_finsetSum _ hi]
  refine integral_mono_ae (integrable_M h) (integrable_finsetSum _ hi) ?_
  filter_upwards [Clocks.empty_stream h hr.stream,amounts_nonneg h] with w hw hn
  obtain ⟨i,hi,hu⟩ := winning_label a ha.1 w
  have hp (j : Fin n) : 0 ≤ (w.1 (a j)).2 :=
    hn _ (Or.inl ⟨a j,hr.active.symm ▸ ⟨j,rfl⟩,rfl⟩)
  have hm : G.M w ≤ (w.1 (a i)).2 := by
    refine M_le_of_forall (hp i) ?_
    rw [Clocks.events_eq hr _ hw]
    rintro e ⟨j,rfl⟩
    exact hu j
  refine le_trans hm ?_
  calc
    _ = share a i (winner a i) w := (indicator_of_mem hi _).symm
    _ ≤ _ := Finset.single_le_sum (f:=fun i => share a i (winner a i) w)
      (fun j _ => by rw [share,indicator];split; exact hp j; exact le_rfl) (Finset.mem_univ i)

theorem selected (hr : Clocks.Realizes G A.X a) (hw : stream w = ∅)
    (hd : (G.events w).InjOn Prod.fst) {i : Fin n} (hi : w ∈ accept A a i) (u : ℝ) :
    G.play (rule A a) (u,w) = ((w.1 (a i)).1,a i+1,(w.1 (a i)).2) := by
  apply Slots.first_eq_of_inj (hd.mono (show G.candidates (rule A a) (u,w) ⊆ G.events w from
    fun _ he => he.1))
  refine ⟨⟨.inl ⟨a i,hr.active.symm ▸ ⟨i,rfl⟩,rfl⟩,i,rfl,hi.1⟩,?_⟩
  rintro e ⟨he,k,hk,hp⟩
  change e ∈ G.events w at he
  rw [Clocks.events_eq hr _ hw] at he
  obtain ⟨j,rfl⟩ := he
  have hj : j = k := a.injective (Nat.succ.inj hk)
  subst k
  by_cases he : j = i
  · subst j;exact le_rfl
  have hh := hi.2 j (Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩) hp
  rw [sub_sub_cancel] at hh
  exact hh

theorem accept_bound (h : G.bounded B) (hr : Clocks.Realizes G A.X a) (ha : A.base) :
    (∑ i, ∫ w, share a i (accept A a i) w ∂G.sample) ≤
      ∫ z, amount (G.play (rule A a) z) ∂uniform.prod G.sample := by
  have := sample_prob h
  have hi (i : Fin n) (_ : i ∈ Finset.univ) := share_int h hr i (accept_meas ha a i)
  let f (w : Sample) := ∑ i, share a i (accept A a i) w
  have hf : Integrable f G.sample := integrable_finsetSum _ hi
  have he : (∑ i, ∫ w, share a i (accept A a i) w ∂G.sample) =
      ∫ z, f z.2 ∂uniform.prod G.sample := by
    rw [integral_prod _ (hf.comp_snd _)]
    dsimp only
    rw [integral_const,probReal_univ,one_smul,
      ← integral_finsetSum _ hi]
  rw [he]
  refine integral_mono_ae (hf.comp_snd _) (Clip.integrable_amount h (legal h hr ha)) ?_
  have hp := measurePreserving_snd (μ:=uniform) (ν:=G.sample)
  filter_upwards [hp.quasiMeasurePreserving.ae (Clocks.empty_stream h hr.stream),
    hp.quasiMeasurePreserving.ae (times_distinct h),hp.quasiMeasurePreserving.ae
      (amounts_nonneg h)] with z hz hd hn
  change f z.2 ≤ amount (G.play (rule A a) z)
  simp only [f,share]
  by_cases hw : ∃ i, z.2 ∈ accept A a i
  · obtain ⟨i,hi⟩ := hw
    have hs := selected hr hz hd hi z.1
    have hm (j : Fin n) (hji : j ≠ i) : z.2 ∉ accept A a j := fun hj => hji
      (a.injective (Nat.succ.inj (congrArg source ((selected hr hz hd hj z.1).symm.trans hs))))
    rw [Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem (hm j hj) _)
      (by simp),indicator_of_mem hi]
    exact (congrArg amount hs).symm.le
  rw [Finset.sum_eq_zero (fun i _ => indicator_of_notMem (fun hi => hw ⟨i,hi⟩) _)]
  rcases G.play_mem_or_expiry (rule A a) z with he|he
  · exact hn _ he
  rw [he]
  exact le_rfl

theorem amount_lower (h : G.bounded B) (hr : Clocks.Realizes G A.X a) (ha : A.base)
    (ht : A.time 1 ≤ 1) :
    A.g * (∫ w, G.M w ∂G.sample) ≤
      ∫ z, amount (G.play (rule A a) z) ∂uniform.prod G.sample := by
  refine (mul_le_mul_of_nonneg_left (winner_bound h hr ha) ha.2.2.1.1.le).trans ?_
  rw [Finset.mul_sum]
  simp_rw [← accept_mean h hr ha ht]
  exact accept_bound h hr ha

end Sharp.PS.Window

