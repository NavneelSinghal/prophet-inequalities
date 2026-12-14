module

public import ProphetSecretary.Proofs.Games.NormalReady
public import ProphetSecretary.Proofs.Games.NormalExcess
public import ProphetSecretary.Proofs.Games.NormalJensen
public import ProphetSecretary.Proofs.Games.NormalOrdinary

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal Classical Topology Sharp.Cloud
namespace Sharp.PS.Normalize
open Game
variable {G : Game} {B x b u : ℝ} {F : Game} {j : ℕ} {μ : Law}

variable {d a : ℝ}

theorem changed_ordinary (G : Game) (a : ℝ) :
    (ordinary (collapse G a)).sample = (ordinary G).sample ∧
    (ordinary (collapse G a)).M = (ordinary G).M := by
  refine ⟨?_,rfl⟩
  have he : (ordinary (collapse G a)).clocks = (ordinary G).clocks := by
    funext i
    by_cases hi : i = 0
    · simp [Game.clocks,hi,ordinary,without,collapse,change]
    · simp [Game.clocks,hi,ordinary,without,collapse,change]
  change ((Measure.infinitePi (ordinary (collapse G a)).clocks).prod _) = _
  rw [he]
  rfl

theorem changed_levels (G : Game) (a : ℝ) : levels (collapse G a) = levels G := by
  have he (j : ℕ) (hj : j ∈ (ordinary G).indices) : (collapse G a).marks j = G.marks j := by
    rcases hj with rfl | ⟨i,hi,rfl⟩
    · rfl
    · exact Function.update_of_ne (show i ≠ 0 from fun e => hi.2 (by simp [e])) _ _
  ext x
  simp only [levels,mem_ofPred_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨j,hj,hx⟩
    exact ⟨j,hj,he j hj ▸ hx⟩
  · rintro ⟨j,hj,hx⟩
    exact ⟨j,hj,by rwa [he j hj]⟩

theorem fail_of_collapse (h : Ready G d) (a : ℝ) {i : ℕ} (hi : i ∈ (ordinary G).active) :
    0 < (collapse G a).law i (Iic 0) := by
  have hne : i ≠ 0 := fun e => hi.2 (by simp [e])
  simpa [collapse,change,hne] using h.fail i hi

theorem ordinary_min (h : F.Extremal) (hc : F.calibrated)
    (hf : ∀ i ∈ (ordinary F).active, 0 < F.law i (Iic 0)) :
    ∀ j ∈ (ordinary F).indices, F.minGap j = 0 := by
  rintro _ (rfl | ⟨i,hi,rfl⟩)
  · unfold minGap
    apply integral_eq_zero_of_ae
    exact (Cal.supported_stream h).mono fun x hx => (hc.2.1 x hx.1.le).2 hx.1 hx.2
  · obtain ⟨B,hb⟩ := h.1.1
    have ho := (hb.2.2.1 i hi.1).1
    refine (hc.1 i hi.1).2.2.2 ?_
    intro ε hε
    refine (hf i hi).trans_le (measure_mono_ae ?_)
    filter_upwards [ho.2.1] with x hx hx'
    exact ⟨(sub_lt_self _ hε).trans_le hx,lt_of_le_of_lt (show x ≤ 0 from hx')
      (lt_add_of_pos_right _ hε)⟩


theorem valid (h : Ready G d) (hu : ∀ F : Game, F.Enlarged → c * F.P ≤ F.V)
    (cal : ∀ F : Game, F.Extremal → F.calibrated)
    (sel : ∀ F : Game, F.Extremal → F.strictSupport)
    (hr : ∀ j ∈ G.indices, ∀ x > 0, 0 < G.R 0 x ∧ G.R 0 x ≤ G.R j x)
    (hpos : 0 < c) (hc : c < 0.723) :
    ∃ E : Normal, E.valid ∧ ∀ n, G.underCount n → E.G.underCount n := by
  obtain ⟨hq,hl⟩ := ordinary_law h hc
  obtain ⟨u,hu',hs⟩ := separation h.ext (cal G h.ext) hr hpos h.active h.pos h.low
  let a := sInf (levels G)
  have he : ∀ x ∈ levels G, u ≤ x := by
    rintro x ⟨hx,j,hj,hx'⟩
    rcases hj with rfl | ⟨i,hi,rfl⟩
    · exact hs 0 (Or.inl rfl) (by decide) x hx hx'
    · exact hs (i+1) (Or.inr ⟨i,hi.1,rfl⟩) hi.2 x hx hx'
  have ha : d < a := hu'.trans_le (le_csInf hl he)
  have hs' : ∀ x ∈ levels G, a ≤ x := fun _ hx => csInf_le ⟨u,he⟩ hx
  let F := collapse G a
  obtain ⟨hb,hf⟩ := collapse_bound h ha
  have hen : F.Enlarged := ⟨⟨_,hb⟩,h.ext.1.2⟩
  have hp : F.P = G.P := collapse_P h ha hs' (ordinary_sample h)
  have hv : F.V = G.V := le_antisymm (collapse_le h ha hen)
    (by rw [h.ext.2.2,← hp]; exact hu F hen)
  have hx : F.Extremal := ⟨hen,h.ext.2.1,hv.trans (by rw [h.ext.2.2,hp])⟩
  have hj : F.J = 1 := h.unit
  obtain ⟨hd,hda,_,hat,ham⟩ := atom_bounds h ha
  have hfail : ∀ i ∈ (ordinary F).active, 0 < F.law i (Iic 0) := fun _ hi => fail_of_collapse h a hi
  refine ⟨⟨F,atom G a,a⟩,?_,fun _ hn => hn⟩
  refine ⟨hx,hj,hf,?_,?_,cal F hx,sel F hx,h.active,?_,?_,?_,hd,hda,hat,?_,?_,
    ordinary_min hx (cal F hx) hfail⟩
  · change F.bounded F.V
    rwa [hv]
  · change F.P = 1 + ∫ w, F.M w ∂F.sample
    rw [P,hj]
  · exact ham.mono fun x hx' => hx'.elim (fun e => e.symm ▸ hd)
      (fun he' => hd.trans (hda.trans he'.1))
  · intro i hi
    have := (hb.2.2.1 i hi.1).1.1
    change (F.law i).real (Ioi 0) < 1
    have hp' : 0 < (F.law i).real (Iic 0) :=
      ENNReal.toReal_pos (hfail i hi).ne' (measure_ne_top _ _)
    rw [← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic]
    exact sub_lt_self _ hp'
  · change prob (ordinary (collapse G a)).sample
      (fun w => (ordinary (collapse G a)).M w = 0) ∈ Ioo (0:ℝ) 1
    rwa [(changed_ordinary G a).1,(changed_ordinary G a).2]
  · change sInf (levels G) = sInf (levels (collapse G a))
    rw [changed_levels]
  · change ∀ᵐ x ∂F.law 0, x = atom G a ∨ x ∈ Ioc a F.V
    rwa [hv]

end Sharp.PS.Normalize
