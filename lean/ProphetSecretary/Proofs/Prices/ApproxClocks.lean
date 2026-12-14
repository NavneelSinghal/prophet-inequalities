module

public import ProphetSecretary.Proofs.Prices.ApproxData
public import ProphetSecretary.Proofs.Games.SlotsCouple

/-! The retained labels share their clocks in the two samples. The slot
clocks still have their product uniform law. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.Prices.Approx
open Game PS

private theorem clocks_map {G : Game} {B : ℝ} (h : G.bounded B) :
    MeasurePreserving (fun w : Sample => fun i : ℕ => (w.1 i).1) G.sample
      (Measure.infinitePi fun _ : ℕ => uniform) := by
  have := clocks_prob h
  have := batches_prob h
  have he (i : ℕ) : (G.clocks i).map Prod.fst = uniform := by
    unfold Game.clocks
    split_ifs with hi
    · have := (h.2.2.1 i hi).1.1
      exact measurePreserving_fst.map_eq
    · exact measurePreserving_fst.map_eq
  have hp : MeasurePreserving (fun w : ℕ → ℝ × ℝ => fun i => (w i).1)
      (Measure.infinitePi G.clocks) (Measure.infinitePi fun _ : ℕ => uniform) := by
    refine ⟨by fun_prop,?_⟩
    simpa only [he] using Measure.infinitePi_map_pi G.clocks
      (f := fun _ => Prod.fst) (fun _ => measurable_fst)
  exact hp.comp (measurePreserving_fst (ν := Measure.infinitePi G.batches))

private theorem select_map {ι : Type} (f : ι → ℕ) (hf : Function.Injective f) :
    MeasurePreserving (fun t : ℕ → ℝ => fun i => t (f i))
      (Measure.infinitePi fun _ : ℕ => uniform) (Measure.infinitePi fun _ : ι => uniform) := by
  let e := Equiv.ofInjective f hf
  let L := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm
  have hr : MeasurePreserving (range f).domRestrict (Measure.infinitePi fun _ : ℕ => uniform)
      (Measure.infinitePi fun _ : range f => uniform) :=
    ⟨by fun_prop,Measure.infinitePi_map_restrict' _⟩
  have hl : MeasurePreserving L (Measure.infinitePi fun _ : range f => uniform)
      (Measure.infinitePi fun _ : ι => uniform) :=
    ⟨L.measurable,Measure.infinitePi_map_piCongrLeft (fun _ : ι => uniform) e.symm⟩
  have he : (fun t : ℕ → ℝ => fun i => t (f i)) = L ∘ (range f).domRestrict := by
    funext t i
    have hh := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => ℝ)
      ((range f).domRestrict t) (e i)
    rw [Equiv.symm_apply_apply] at hh
    exact hh.symm
  rw [he]
  exact hl.comp hr

theorem clocks {E : Normal} (h : E.valid) (n : ℕ) (hn : 1 ≤ n) :
    ∃ μ : Measure (Sample × Sample), coupling (approx E n) E.ordinary μ ∧
      MeasurePreserving (fun z : Sample × Sample => fun i : Fin n => (z.1.1 i).1)
        μ (Slots.clocksLaw n) ∧
      ∀ᵐ z ∂μ, ∀ k : ℕ, (z.1.1 (n+k)).1 = (z.2.1 k).1 := by
  have := sample_prob (ordinary_bound h)
  have := sample_prob (approx_bound h hn)
  have : StandardBorelSpace (ℕ → Batch) := StandardBorelSpace.pi_countable (α:=fun _ : ℕ => Batch)
  have : StandardBorelSpace (ℕ → ℝ × ℝ) :=
    StandardBorelSpace.pi_countable (α:=fun _ : ℕ => ℝ × ℝ)
  have : StandardBorelSpace Sample := StandardBorelSpace.prod
  have ho := clocks_map (ordinary_bound h)
  have ha := clocks_map (approx_bound h hn)
  have hs := (select_map (fun k : ℕ => n+k) (fun _ _ he => Nat.add_left_cancel he)).comp ha
  obtain ⟨μ,_,hfst,hsnd,he⟩ := Slots.couple hs.measurable ho.measurable
    (hs.map_eq.trans ho.map_eq.symm)
  refine ⟨μ,⟨hfst.map_eq,hsnd.map_eq⟩,?_,he.mono fun _ hz k => congrFun hz k⟩
  have hf := (select_map (fun i : Fin n => i.val) Fin.val_injective).comp (ha.comp hfst)
  rw [Measure.infinitePi_eq_pi] at hf
  exact hf

end Sharp.Prices.Approx
