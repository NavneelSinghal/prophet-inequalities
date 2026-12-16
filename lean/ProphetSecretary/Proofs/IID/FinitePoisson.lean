module

public import ProphetSecretary.Proofs.IID.FinitePoissonOnline
public import ProphetSecretary.Proofs.IID.FinitePoissonTransform
public import ProphetSecretary.Proofs.IID.FinitePoissonStep
public import ProphetSecretary.Proofs.IID.FinitePoissonEndpoint
public import ProphetSecretary.Proofs.IID.Bellman

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace Sharp.IID
open FinitePoisson

theorem Ranked.CP_le_ratio (I : Ranked) : CP ≤ I.ratio := by
  rw [reduce_inf_poisson, infRates]
  refine csInf_le ⟨0,?_⟩ ⟨I,mem_univ _,rfl⟩
  rintro _ ⟨J,_,rfl⟩
  exact J.ratio_nonneg

/-- ps/finite-poisson-comparison.tex, Proposition prop:finite. The rank
transformation preserves the prophet's value. The comparison with a
finite online rule follows from the two Bellman equations applied to
the polynomials for the remaining ordinary labels. -/
theorem finite_to_poisson_verified (n : ℕ) (hn : 2 ≤ n) : CP ≤ cn n := by
  apply endpoint n hn
  intro d μ hd hμ hr hp hq
  obtain ⟨I,y,hT,hP⟩ := transform_exists n hn d μ hd hμ hr hp hq
  have he := bellman_verified I
  rw [← hP]
  exact ((le_div_iff₀ I.prophet_pos).mp I.CP_le_ratio).trans
    (online_bound hn hd he.1 he.2.2.2.2.1 (one_step hn hd hμ hT) hT.det)

end Sharp.IID
