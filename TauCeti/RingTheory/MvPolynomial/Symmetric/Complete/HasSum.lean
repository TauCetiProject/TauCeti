/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# The generating series of the complete homogeneous symmetric polynomials, evaluated

The generating function `∑ₙ hₙ tⁿ = ∏ᵢ (1 - xᵢ t)⁻¹` of formal power series
(`TauCeti.mk_aeval_hsymm_eq_prod_mk_pow`) is at `t = 1` an identity of convergent series for
elements `xᵢ` of norm less than one in a normed field.

## Main results

* `TauCeti.hasSum_aeval_hsymm`: `∑ₙ hₙ(x) = ∏ᵢ (1 - xᵢ)⁻¹`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, §I.2.
-/

public section

open Finset MvPolynomial

namespace TauCeti

variable {R 𝕜 σ : Type*} [CommSemiring R] [NormedField 𝕜] [Algebra R 𝕜] [Fintype σ]

/-- **The generating function of the complete homogeneous symmetric polynomials**, evaluated:
`∑ₙ hₙ(x) = ∏ᵢ (1 - xᵢ)⁻¹` for elements `xᵢ` of norm less than one. -/
theorem hasSum_aeval_hsymm [DecidableEq σ] {x : σ → 𝕜} (hx : ∀ i, ‖x i‖ < 1) :
    HasSum (fun n : ℕ ↦ aeval x (hsymm σ R n)) (∏ i, (1 - x i)⁻¹) := by
  have h := (Equiv.sigmaFiberEquiv fun d : σ → ℕ ↦ ∑ i, d i).hasSum_iff.2
    (hasSum_prod_geometric_of_norm_lt_one hx)
  refine h.sigma fun n ↦ ?_
  have hs := (Finset.hasSum (piAntidiag univ n) fun d : σ → ℕ ↦ ∏ i, x i ^ d i)
  have hmem (d : σ → ℕ) : ∑ i, d i = n ↔ d ∈ piAntidiag univ n := by simp
  simpa [hsymm_eq_sum_piAntidiag, Function.comp_def] using
    (Equiv.subtypeEquivRight hmem).hasSum_iff.2 hs

end TauCeti
