/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.IdealEnvelope.Completion
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic

/-!
# The divided powers of `μ` in the completed envelope of an ideal

Let `S` be a perfect ring of characteristic `p`, let `ε : S`, and put `μ = [ε] - 1` and
`ξ = xi p ε` in `W(S)`, so that `μ = ξ φ⁻¹(μ)`. If an ideal `I` of `W(S)` contains `ξ`, then `μ` lies
in the divided-power ideal of the completed envelope of `I`, and its divided powers are
`φ⁻¹(μ) ^ n` times those of `ξ`.

## Main results

* `TauCeti.periodPDEnvelopeOfIdeal.Completion.algebraMap_mu_mem_pdIdeal`
* `TauCeti.periodPDEnvelopeOfIdeal.Completion.dividedPowers_dpow_algebraMap_mu`
-/

public section

namespace TauCeti.periodPDEnvelopeOfIdeal.Completion

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)] {I : Ideal (WittVector p S)} {ε : S}

variable {p} in
/-- If `I` contains `ξ = xi p ε`, then `μ = ξ φ⁻¹(μ)` lies in the divided-power ideal of the
completed envelope of `I`. -/
theorem algebraMap_mu_mem_pdIdeal (hξ : Perfectoid.xi p ε ∈ I) :
    algebraMap _ (Completion p I) (Perfectoid.mu p ε) ∈ pdIdeal p I :=
  algebraMap_mem_pdIdeal p I
    (Perfectoid.mu_eq_xi_mul_frobeniusEquiv_symm p ε ▸ I.mul_mem_right _ hξ)

/-- Let `ξ = xi p ε` lie in `I`, and let `μ = [ε] - 1`, so that `μ = ξ φ⁻¹(μ)`. In the completed
divided-power envelope of `I`, the divided powers of `μ` are `φ⁻¹(μ) ^ n` times those of `ξ`. -/
theorem dividedPowers_dpow_algebraMap_mu (hξ : Perfectoid.xi p ε ∈ I) (n : ℕ) :
    (dividedPowers p I).dpow n (algebraMap _ (Completion p I) (Perfectoid.mu p ε)) =
      algebraMap _ (Completion p I)
          ((_root_.WittVector.frobeniusEquiv p S).symm (Perfectoid.mu p ε)) ^ n *
        (dividedPowers p I).dpow n (algebraMap _ (Completion p I) (Perfectoid.xi p ε)) := by
  conv_lhs => rw [Perfectoid.mu_eq_xi_mul_frobeniusEquiv_symm, mul_comm, map_mul,
    (dividedPowers p I).dpow_mul (algebraMap_mem_pdIdeal p I hξ)]

end TauCeti.periodPDEnvelopeOfIdeal.Completion
