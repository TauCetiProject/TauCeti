/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Raw balancing for numerical modular data

`TauCeti.NumericalModularData.RawBalancing` is the inverse-twist balancing identity of numerical
modular data in the raw convention of Ng–Rowell–Wen, Proposition II.1(10): the two external twists
appear directly and the summation-index twist is inverted. It is the single raw balancing
predicate of the library; an admissibility predicate for numerical modular data should state its
balancing item through it.

## References

* S.-H. Ng, E. C. Rowell, X.-G. Wen, *Classification of modular data up to rank 12*,
  [arXiv:2308.09670v2](https://arxiv.org/abs/2308.09670v2), Proposition II.1(10).
-/

public section

open scoped BigOperators

namespace TauCeti.NumericalModularData

variable {ι : Type*} [Fintype ι]

/-- The inverse-twist balancing identity in the raw numerical convention. -/
def RawBalancing (S : ι → ι → ℂ) (twists : ι → ℂ) (dimensions : ι → ℝ)
    (fusion : ι → ι → ι → ℕ) : Prop :=
  ∀ i j, S i j = twists i * twists j *
    ∑ k, (fusion i j k : ℂ) * (twists k)⁻¹ * (dimensions k : ℂ)

/-- Unfolding `RawBalancing` into its defining identity. -/
theorem rawBalancing_iff {S : ι → ι → ℂ} {twists : ι → ℂ} {dimensions : ι → ℝ}
    {fusion : ι → ι → ι → ℕ} :
    RawBalancing S twists dimensions fusion ↔ ∀ i j, S i j = twists i * twists j *
      ∑ k, (fusion i j k : ℂ) * (twists k)⁻¹ * (dimensions k : ℂ) :=
  Iff.rfl

end TauCeti.NumericalModularData
