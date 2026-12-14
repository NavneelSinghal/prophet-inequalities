module

public import ProphetSecretary.Extremal
public import ProphetSecretary.Proofs.Finite.Half
public import ProphetSecretary.Proofs.Witness.Bound
public import ProphetSecretary.Proofs.Games.Restricted
public import ProphetSecretary.Proofs.Games.SlotsComparison
public import ProphetSecretary.Proofs.Games.SlotsForward
public import ProphetSecretary.Proofs.Games.FlowComparison
public import ProphetSecretary.Proofs.Games.FlowEquation
public import ProphetSecretary.Proofs.Games.FlowSlots
public import ProphetSecretary.Proofs.Games.TrialDerivative
public import ProphetSecretary.Proofs.Games.ProphetLabel
public import ProphetSecretary.Proofs.Games.ProphetStream
public import ProphetSecretary.Proofs.Games.CalUnique
public import ProphetSecretary.Proofs.Games.SelectTail
public import ProphetSecretary.Proofs.Games.SelectStrict
public import ProphetSecretary.Proofs.Games.SelectMean
public import ProphetSecretary.Proofs.Games.SmallFinal
public import ProphetSecretary.Proofs.Games.FloorFinal
public import ProphetSecretary.Proofs.Games.NormalFinal
public import ProphetSecretary.Proofs.Games.CompactRows
public import ProphetSecretary.Proofs.Games.CompactExtract
public import ProphetSecretary.Proofs.Games.CompactMake
public import ProphetSecretary.Proofs.Games.CompactProphet
public import ProphetSecretary.Proofs.Games.CompactOnline
public import ProphetSecretary.Proofs.Games.Prize
public import ProphetSecretary.Proofs.Games.CutPolicy
public import ProphetSecretary.Proofs.Games.NextStep
public import ProphetSecretary.Proofs.Games.Clip
public import ProphetSecretary.Proofs.Games.ClipDone
public import ProphetSecretary.Proofs.Games.CountLimit
public import ProphetSecretary.Proofs.Games.CountPath
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real
open scoped Classical Topology ENNReal BigOperators

namespace Sharp.PS

/-- ps/at.tex:47 · lemma lem:slots -/
theorem slots (G : Game) (ν : Law) (B : ℝ) (hν : positiveMarks ν B)
    (hG : G.bounded B) (h0 : G.bonus = 0) (s : ℝ) (hs : s ∈ Ioc 0 1) :
    let F := G.subset G.active s
    (∀ (m N : ℕ), 1 ≤ m → N ≤ m →
      let S := F.addStream (ENNReal.ofReal ((N:ℝ)/m) • ν)
      let L := F.slots m N ν
      let γ := ν.real univ
      maxLaw (ENNReal.ofReal ((N:ℝ)/m) • ν) =
        (Measure.pi (fun _ : Fin N => maxLaw ((m : ℝ≥0∞)⁻¹ • ν))).map
          (fun x => sSup (insert 0 (range x))) ∧
      S.sample.map S.M = L.sample.map L.M ∧
      |S.V-L.V| ≤ (B+G.J)*(Real.pi*γ/(2*sqrt m)+γ^2/(2*m))) ∧
    Tendsto (F.slotError ν s) atTop (𝓝 0) := by
  refine Slots.of_online_bound G ν B hν hG h0 s hs ?_
  exact Flow.online (Flow.finite_reverse Flow.first_equation)
    (Game.bounded_subset hG G.active ⟨hs.1.le,hs.2⟩) h0 hν
    (add_le_add le_rfl (mul_le_of_le_one_left hG.2.1 hs.2))

theorem slot_estimate (d B : ℝ) (ν : Law) (hd : d ∈ Icc 0 B) (hν : positiveMarks ν B) :
    Slots.online_bound (restricted d 0 0) ν B := by
  have he := (slots _ ν B hν (Restricted.background hd) rfl 1 ⟨zero_lt_one, le_rfl⟩).1
  have hbg : (restricted d 0 0).subset (restricted d 0 0).active 1 = restricted d 0 0 := by
    simp [Game.subset,restricted]
  intro m N hm hN
  have hin := (he m N hm hN).2.2
  rw [hbg] at hin
  simpa only [restricted,add_zero,Slots.error] using hin

theorem zero_running_comparison {d B : ℝ} {ν : Law} (hd : d ∈ Icc 0 B)
    (hν : positiveMarks ν B) : C * (restricted d ν 0).P ≤ (restricted d ν 0).V :=
  Restricted.stream_comparison hd hν (slot_estimate d B ν hd hν)

/-- ps/intro.tex:123 · proposition thm:restricted -/
theorem restricted_stream : C < 0.72263539 ∧
    ∀ d ≥ 0, ∀ (ν : Law) (J : ℝ), 0 ≤ J → ν univ < ⊤ →
      (∃ B, ∀ᵐ x ∂ν, x ∈ Icc 0 B) → C * (restricted d ν J).P ≤ (restricted d ν J).V := by
  refine ⟨Witness.bound, ?_⟩
  intro d hd ν J hJ hν hB
  have hC : 0 ≤ C := le_trans (by norm_num : (0:ℝ) ≤ 1/2) (Finite.half_c.trans Finite.c_le_C)
  exact Game.Prize.restricted_comparison hd hJ hC hν hB zero_running_comparison

/-- ps/intro.tex:161 · lemma lem:half -/
theorem first_bound : 1/2 ≤ c ∧ c ≤ C ∧ C < 0.723 := by
  exact ⟨Finite.half_c, Finite.c_le_C, Witness.bound.trans (by norm_num)⟩

/-- ps/at.tex:201 · proposition at:universal -/
theorem universal (G : Game) (hG : G.Enlarged) : c * G.P ≤ G.V := by
  obtain ⟨⟨B,h⟩,hb,_⟩ := hG
  refine Cut.universal ?_ h hb
  intro F ν A hF hν hj hbonus m N hm hN
  have he := ((slots F ν A hν hF hbonus 1 ⟨zero_lt_one,le_rfl⟩).1 m N hm hN).2.2
  have hs : F.subset F.active 1 = F := by simp [Game.subset]
  rw [hs] at he
  simpa only [hj,add_zero,Slots.error] using he

/-- ps/at.tex:568 · lemma lem:slope -/
theorem time_and_stopping (G : Game) (hG : G.Enlarged) (hJ : 0 < G.J) :
    let slope := fun s₀ : ℝ => ∃ κ > (0:ℝ), ∀ S ⊆ G.active, ∀ s ∈ Ioc (0:ℝ) 1,
      s₀ ≤ s → ∀ t ∈ Ioc s 1, κ*(t-s) ≤ G.v S t-G.v S s
    (∀ s₀ ∈ Ioo (0:ℝ) 1, slope s₀) ∧ (G.finiteCount → slope 0) ∧
    (∀ S ⊆ G.active, ContinuousOn (G.v S) (Ioc 0 1)) ∧ G.Legal G.optimal ∧
    G.value G.optimal = G.V ∧ ∀ᵐ ω ∂G.sample, ∀ e ∈ G.events ω,
      amount e ≠ G.price {b ∈ G.events ω | b.1 < e.1} e := by
  obtain ⟨⟨B,h⟩,hb,_⟩ := hG
  exact ⟨fun _ hs => Time.positive h hJ hb hs,Time.finite h hJ hb,
    fun S _ => (Cut.continuous_v h hb S).mono Ioc_subset_Icc_self,
    Cut.legal_opt h hb hJ,Next.optimal h hb hJ,Time.no_ties h hJ hb⟩

/-- ps/at.tex:262 · lemma at:clip -/
theorem clip (n : ℕ) (X : Family n) (hX : ∀ i, Offer (X i)) :
    let G := clipped X
    c*G.P ≤ G.V ∧ G.V ≤ secretary X ∧ prophet X ≤ G.P ∧ G.J ≤ G.V := by
  refine ⟨universal _ (Clip.enlarged hX),?_,Clip.prophet_le hX,Clip.running_le hX⟩
  apply Clip.online_le hX
  intro hj
  have ho := time_and_stopping _ (Clip.enlarged hX) hj
  exact ⟨ho.2.2.2.1,ho.2.2.2.2.1⟩

/-- ps/at.tex:329 · lemma at:counts -/
theorem counts (n : ℕ → ℕ) (X : (k : ℕ) → Family (n k))
    (hX : ∀ k, Valid (X k) ∧ prophet (X k) = 1)
    (hc : Tendsto (fun k => secretary (X k)) atTop (𝓝 c)) :
    let f := fun x k => (clipped (X k)).count x
    (∀ x > 0, BddAbove (range (f x))) ∧
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ x ∈ Ioo (0:ℝ) δ,
      log (1+limsup (f x) atTop) ≤ K*(1+log (1/x)^2) := by
  refine CountLimit.counts n X hX hc
    ((by norm_num : (0:ℝ) ≤ 1/2).trans first_bound.1) (first_bound.2.1.trans_lt first_bound.2.2)
    (fun k => (clip _ _ (hX k).1.2.1).2)
    (fun k hk => Game.Prize.widen (Clip.bounded (hX k).1.2.1) hk) ?_
  intro k h x y u hx hxy hu
  exact Late.wait_bound universal h (finite_Iio _) rfl rfl hx hxy hu

/-- ps/at.tex:397 · proposition at:compactprop -/
theorem compactness : (∃ G : Game, G.CompactGame) ∧
    ∀ n, approaching n → ∃ G : Game, G.CompactGame ∧ G.underCount n := by
  have hc := (by norm_num : (0:ℝ) < 1/2).trans_le first_bound.1
  have hc1 := first_bound.2.1.trans_lt (first_bound.2.2.trans (by norm_num : (0.723:ℝ) < 1))
  have main (N : Option ℕ) (hn : ∀ n, N = some n → approaching n) :
      ∃ F : Game, F.CompactGame ∧ ∀ n, N = some n → F.underCount n := by
    obtain ⟨Γ,h⟩ := Compact.rows N hn hc1 clip counts
    obtain ⟨Δ,J,g,r,hd,hj,hl,ht,hs,ha,hr,hz⟩ := Compact.extract h
    obtain ⟨F,hF⟩ := Compact.make hd hj hl ht hs ha hr hz hc
    have hp := Compact.prophet_value hF hc1
    have hv := Compact.online_value hF hc1
    have hu := universal F hF.enlarged
    have hp' : F.P = 1 := le_antisymm
      ((mul_le_mul_iff_right₀ hc).mp (by simpa using hu.trans hv)) hp
    have he : F.V = c := le_antisymm hv (by simpa [hp'] using hu)
    exact ⟨F,⟨⟨hF.enlarged,(sub_pos.mpr hc1).trans_le hF.price.1,by rw [hp',he,mul_one]⟩,
      hp',he,hF.price,hF.bounded,hF.rough⟩,hF.size⟩
  constructor
  · obtain ⟨G,h,_⟩ := main none (by simp)
    exact ⟨G,h⟩
  · intro n hn
    obtain ⟨G,h,hg⟩ := main (some n) (by rintro _ he; cases he; exact hn)
    exact ⟨G,h,hg n rfl⟩

/-- ps/at.tex:744 · lemma at:variation -/
theorem first_variations (G : Game) (hG : G.Enlarged) (hJ : 0 < G.J) :
    variation G Game.V G.A ∧ variation G Game.P G.excess :=
  ⟨Trial.online hG (Trial.first hG hJ), Prophet.label hG, Prophet.stream hG⟩

/-- ps/at.tex:838 · lemma lem:cal -/
theorem calibration (G : Game) (hG : G.Extremal) : G.calibrated :=
  Cal.calibration ⟨hG,universal,first_variations G hG.1 hG.2.1⟩
    ((by norm_num : (0:ℝ) < 1/2).trans_le first_bound.1)

/-- ps/at.tex:932 · lemma at:delete -/
theorem selection (G : Game) (hG : G.Extremal) :
    (∀ j ∈ G.indices, ∀ x > 0, 0 < G.R 0 x ∧ G.R 0 x ≤ G.R j x) ∧ G.strictSupport ∧
    (G.CompactGame → Summable (fun i : G.active => ∫ x, x ∂G.law i) ∧
      Integrable id G.ν ∧ IntegrableOn G.count (Ioc 0 c) ∧
      (∑' i : G.active, ∫ x, x ∂G.law i) + (∫ x, x ∂G.ν) = ∫ x in (0:ℝ)..c, G.count x) := by
  have hc : 0 < c := (by norm_num : (0:ℝ) < 1/2).trans_le first_bound.1
  have he : 0 < 1 - c := by
    have := first_bound.2.1.trans_lt first_bound.2.2
    linarith
  have hcal := calibration G hG
  have hr := Select.R_pos hG he hcal.2.2.2.2.2.1
  have hm := Select.R_le hG
  refine ⟨fun j hj x hx => ⟨hr x hx,hm j hj x⟩,
    Select.strict hG hcal hc (fun j hj x hx => (hr x hx).trans_le (hm j hj x)),?_⟩
  intro h
  have hi := Select.count_integrable h hcal he
  obtain ⟨hs,hν,ht⟩ := Select.mean_identity h.2.2.2.2.1 hi
  exact ⟨hs,hν,hi,ht⟩

/-- ps/at.tex:1042 · lemma at:small -/
theorem small_amounts (G : Game) (hG : G.CompactGame) (ω : ℝ → ℝ)
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∀ ε > (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ F, G.lowChange b (ω b) F →
      ∀ j ∈ G.indices, ∀ y ∈ Ioc 0 b,
        |F.R j y / y - G.α j/G.K₀| < ε ∧ |F.A j y / y^2 - G.α j/(2*G.K₀)| < ε := by
  obtain ⟨hl,hs,_⟩ := (selection G hG.1).2.2 hG
  exact Small.estimates hG.1 ⟨hl,hs⟩ hω

/-- ps/at.tex:1152 · proposition at:floor -/
theorem positive_floor (G : Game) (hG : G.CompactGame) :
    ∃ b > (0:ℝ), ∀ᵐ ω ∂G.sample, b ≤ G.M ω := by
  have hc := first_bound.2.1.trans_lt first_bound.2.2
  refine Floor.positive universal ((by norm_num : (0:ℝ) < 1/2).trans_le first_bound.1)
    (hc.trans (by norm_num)) calibration ?_ hG
  intro F hF
  obtain ⟨hl,hs,_⟩ := (selection F hF.1).2.2 hF
  exact ⟨hl,hs⟩

/-- ps/at.tex:1321 · theorem thm:attain -/
theorem normalized : (∃ E : Normal, E.valid) ∧
    ∀ n, approaching n → ∃ E : Normal, E.valid ∧ E.G.underCount n := by
  have hc := (by norm_num : (0:ℝ) < 1/2).trans_le first_bound.1
  have hs := first_bound.2.1.trans_lt first_bound.2.2
  have main (G : Game) (h : G.CompactGame) :
      ∃ E : Normal, E.valid ∧ ∀ n, G.underCount n → E.G.underCount n := by
    obtain ⟨F,d,hF,hn⟩ := Normalize.ready h (positive_floor G h) (calibration G h.1)
      (selection G h.1).1 hc
    obtain ⟨E,he,hu⟩ := Normalize.valid hF universal calibration
      (fun H hH => (selection H hH).2.1) (selection F hF.ext).1 hc hs
    exact ⟨E,he,fun n hng => hu n (hn n hng)⟩
  constructor
  · obtain ⟨G,h⟩ := compactness.1
    obtain ⟨E,he,_⟩ := main G h
    exact ⟨E,he⟩
  · intro n hn
    obtain ⟨G,h,hg⟩ := compactness.2 n hn
    obtain ⟨E,he,hu⟩ := main G h
    exact ⟨E,he,hu n hg⟩

end Sharp.PS
