module

public import ProphetSecretary.Proofs.Windows.StripLift

/-! The recurrence uses the minimum of the eligible weights over each
time block. This makes the cumulative sum affine on that block. The
pointwise comparison below is sufficient even when a block is split. -/
@[expose] public section
noncomputable section
namespace Sharp.Windows.Strip
open StripChord WeightsMesh StripDP

def Input.replaceOmega (p : Input) (w : ℕ → ℤ) := {p with omega := w}
def Input.leOmega (p : Input) (w : ℕ → ℤ) (i : ℕ) := decide (0 ≤ w i ∧ w i ≤ p.omega i)

variable {p : Input} {r : Row} {w : ℕ → ℤ}

structure BlockWeight (p : Input) (r : Row) (w : ℕ → ℤ) : Prop where
  proof : MeshProof p r
  le : Span (p.leOmega w) 0 4000

theorem BlockWeight.checks (h : BlockWeight p r w) :
    Checks ((p.replaceOmega w).test r) (scaled p.weight) (scaled p.ratio) (scaled w) := by
  have hc := h.proof.weights
  have hw (i : ℕ) (hi : i < 4000) : 0 ≤ scaled w i ∧ scaled w i ≤ scaled p.omega i := by
    obtain ⟨hl,hu⟩ := of_decide_eq_true (h.le i (Nat.zero_le _) hi)
    exact ⟨div_nonneg (by exact_mod_cast hl) S_pos.le,
      div_le_div_of_nonneg_right (Int.cast_le.mpr hu) S_pos.le⟩
  refine ⟨hc.size,hc.rate,hc.L,hc.U,hc.nn,?_,hc.slope,?_⟩
  · intro i hi
    exact ⟨(hc.cap i hi).1,(hc.cap i hi).2.1,(hw i hi).1⟩
  · intro j hj k hl hk
    exact (hw j hj).2.trans (hc.bound j hj k hl hk)

theorem BlockWeight.params (h : BlockWeight p r w) : Parameters ((p.replaceOmega w).test r) r := by
  have u := h.proof.params
  exact ⟨u.rate,u.beta,u.left,u.right,u.time,u.prob,u.star,u.interval,u.cap,u.knot,
    u.minimum,u.nodes,u.low⟩

theorem BlockWeight.valid (h : BlockWeight p r w) : ((p.replaceOmega w).full r).valid :=
  h.params.valid ((p.replaceOmega w).shape r) h.checks

theorem BlockWeight.done (h : BlockWeight p r w) {g : ℚ} {v : Exact.Vertices}
    {active : Bool} {lambda : ℤ} (hg : (g:ℝ) = reward r.base)
    (hv : Exact.Covers g v) (hp : p.d.check g v r.path = true)
    (hl : active = true → logTest r lambda = true)
    (he : ∀ i, p.d.early i = if active then Early.early (gInt r.base) lambda i else 0)
    (hd : Discount ((p.replaceOmega w).full r)) (hc : RowCosts (p.replaceOmega w) r) :
    ∃ a : Test, Evidence r a := by
  obtain ⟨ho,d,hs,⟨b⟩⟩ := hc
  exact ⟨_,certify h.params ((p.replaceOmega w).shape r) h.checks
    ⟨p.d,v,g,active,lambda,hg,hv,hp,(p.replaceOmega w).grid r,hl,he,hd⟩ ho hs b⟩

end Sharp.Windows.Strip
