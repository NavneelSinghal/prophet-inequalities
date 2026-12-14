module

public import ProphetSecretary.Proofs.Games.ThinCouple
public import ProphetSecretary.Proofs.Games.ThinPolicy

/-! The stream player reads fresh coins in arrival order within each band.
Conditionally on the observations this is a permutation of the private
randomness used in the thinning calculation. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Thin
open Game
variable {G H : Game} {B p : ℝ}

def extend {n : ℕ} (a : Fin n → ℕ) : Equiv.Perm ℕ :=
  if ha : Function.Injective a then
    (Equiv.Perm.exists_extending_pair Fin.val a Fin.val_injective ha).choose
  else Equiv.refl _

theorem extend_spec {n : ℕ} {a : Fin n → ℕ} (ha : Function.Injective a)
    (i : Fin n) : extend a i = a i := by
  rw [extend,dite_eq_left ha]
  exact (Equiv.Perm.exists_extending_pair Fin.val a Fin.val_injective ha).choose_spec i

def order (G : Game) (k n : ℕ) (w : Sample) (i : Fin n) :=
  rank (G.events w) k ((w.2 k).2 i).1

def rearrange (G : Game) (k n : ℕ) (w : Sample) (q : ℕ → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) (extend (order G k n w)) q

theorem rearrange_meas (G : Game) (k n : ℕ) :
    Measurable (fun z : Sample × Tape => rearrange G k n z.1 (z.2 k)) := by
  have hm : Measurable (order G k n) := by
    unfold order
    apply Measurable.of_eval
    intro i
    have ht : Measurable (fun w : Sample => ((w.2 k).2 i.val).1) := by fun_prop
    have hu := (measurable_rank G k).comp (measurable_id.prodMk ht)
    simp only [Function.comp_def,id_eq] at hu
    exact hu
  have he : Measurable (fun z : (Fin n → ℕ) × (ℕ → ℝ) =>
      MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) (extend z.1) z.2) :=
    measurable_from_prod_countable_right fun a => (MeasurableEquiv.piCongrLeft
      (fun _ : ℕ => ℝ) (extend a)).measurable
  have hq : Measurable (fun z : Sample × Tape => z.2 k) := by fun_prop
  unfold rearrange
  have hh := he.comp ((hm.comp measurable_fst).prodMk hq)
  simp only [Function.comp_def] at hh
  exact hh

def shuffle (G : Game) (w : Sample) (q : Tape) : Tape :=
  fun k => rearrange G k (w.2 k).1 w (q k)

theorem shuffle_meas (G : Game) :
    Measurable (fun z : Sample × Tape => (z.1,shuffle G z.1 z.2)) := by
  refine measurable_fst.prodMk (Measurable.of_eval fun k => ?_)
  have hm : Measurable (fun z : ℕ × Sample × Tape =>
      rearrange G k z.1 z.2.1 (z.2.2 k)) :=
    measurable_from_prod_countable_right (rearrange_meas G k)
  have hn : Measurable (fun z : Sample × Tape => (z.1.2 k).1) := by fun_prop
  unfold shuffle
  have hu := hm.comp (hn.prodMk measurable_id)
  simp only [Function.comp_def,id_eq] at hu
  exact hu

theorem shuffle_map (G : Game) (w : Sample) : MeasurePreserving (shuffle G w) tape tape := by
  have := coins_prob
  have hp (k : ℕ) : MeasurePreserving (rearrange G k (w.2 k).1 w) coins coins :=
    ⟨(MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) _).measurable,
      Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => uniform) _⟩
  exact Cut.mapFamily hp

theorem shuffle_joint (G : Game) : MeasurePreserving
    (fun z : Sample × Tape => (z.1,shuffle G z.1 z.2))
    (G.sample.prod tape) (G.sample.prod tape) := by
  have := tape_prob
  have hm := shuffle_meas G
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.prod_apply (hm hs),Measure.prod_apply hs]
  apply lintegral_congr
  intro w
  exact (shuffle_map G w).measure_preimage (measurable_prodMk_left hs).nullMeasurableSet


theorem filtered_eq (h : G.bounded B) (p : ℝ) :
    ∀ᵐ w ∂G.sample, ∀ q : Tape,
      filtered p (shuffle G w q) (G.events w) = thinned p G w q := by
  filter_upwards [rank_inj h,Cut.cloud_band h] with w hi hw q
  have hc (k i : ℕ) (hl : i < (w.2 k).1) :
      shuffle G w q k (rank (G.events w) k ((w.2 k).2 i).1) = q k i := by
    let a := order G k (w.2 k).1 w
    have ha : Function.Injective a :=
      fun x y he => Fin.ext (hi k x.isLt y.isLt he)
    let j : Fin (w.2 k).1 := ⟨i,hl⟩
    change MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) (extend a) (q k) (a j) = q k j
    rw [← extend_spec ha j,MeasurableEquiv.piCongrLeft_apply_apply]
  ext e
  constructor
  · rintro ⟨(⟨i,hi',rfl⟩|⟨a,hs,rfl⟩),hr⟩
    · exact Or.inl ⟨i,hi',rfl⟩
    obtain ⟨k,i,hl,rfl⟩ := mem_iUnion.mp hs
    have hb := hw k _ ⟨i,hl,rfl⟩
    have hu := hr.resolve_left (not_not.mpr rfl) k hb
    change shuffle G w q k (rank (G.events w) k ((w.2 k).2 i).1) ≤ p at hu
    rw [hc k i hl] at hu
    exact Or.inr ⟨_,mem_iUnion.mpr ⟨k,i,⟨hl,hu⟩,rfl⟩,rfl⟩
  · rintro (⟨i,hi',rfl⟩|⟨a,hs,rfl⟩)
    · exact ⟨Or.inl ⟨i,hi',rfl⟩,Or.inl (Nat.succ_ne_zero _)⟩
    obtain ⟨k,i,⟨hl,hp⟩,rfl⟩ := mem_iUnion.mp hs
    refine ⟨Or.inr ⟨_,mem_iUnion.mpr ⟨k,i,hl,rfl⟩,rfl⟩,Or.inr ?_⟩
    intro l hl'
    have hkl : k = l := by
      by_contra he
      exact disjoint_left.mp (band_disjoint he) (hw k _ ⟨i,hl,rfl⟩) hl'
    subst l
    exact (hc k i hl).le.trans hp

theorem ordered_coupling (h : G.bounded B) (hH : H.bounded B)
    (ha : H.active = G.active) (hl : H.law = G.law)
    (hp : p ∈ Icc 0 1) (hν : H.ν = ENNReal.ofReal p • G.ν) :
    ∃ ρ : Measure (Sample × Sample × Tape), IsProbabilityMeasure ρ ∧
      MeasurePreserving Prod.fst ρ H.sample ∧
      MeasurePreserving (fun w => (w.2.1,shuffle G w.2.1 w.2.2)) ρ (G.sample.prod tape) ∧
      ∀ᵐ w ∂ρ, H.events w.1 = filtered p (shuffle G w.2.1 w.2.2) (G.events w.2.1) := by
  obtain ⟨ρ,hρ,hm,hn,he⟩ := coupling h hH ha hl hp hν
  have := tape_prob
  refine ⟨ρ,hρ,hm,(shuffle_joint G).comp hn,?_⟩
  have hh := measurePreserving_fst.comp hn
  filter_upwards [he,hh.quasiMeasurePreserving.ae (filtered_eq h p)] with w hw he'
  exact hw.trans (he' w.2.2).symm

end Sharp.PS.Thin
