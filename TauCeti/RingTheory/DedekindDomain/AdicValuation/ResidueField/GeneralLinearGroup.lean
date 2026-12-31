/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# General linear groups over residue fields of adic completions

For a Dedekind domain `R` with fraction field `K` and a finite set `S` of height-one primes, the
residue field of the completed ring of integers `𝒪_w` at each `w ∈ S` has cardinality
`Ideal.absNorm w.asIdeal` (or `0` if infinite). When the matrix index type `n` has a single
element, the product `∏_{w ∈ S} GL n k_w` therefore has order `∏_{w ∈ S} (Ideal.absNorm w - 1)`.

## Main results

* `TauCeti.natCard_pi_GL_residueField_adicCompletionIntegers_of_unique`: the order of
  `∏_{w ∈ S} GL n k_w` for a `Unique` index type `n` is `∏_{w ∈ S} (Ideal.absNorm w.asIdeal - 1)`.
-/

public section

open IsDedekindDomain

namespace TauCeti

/-- For a finite set `S` of height-one primes of a Dedekind domain `R` with fraction field `K` and
a `Unique` index type `n`, the product `∏_{w ∈ S} GL n k_w` over the residue fields of the
completed rings of integers has order `∏_{w ∈ S} (Ideal.absNorm w.asIdeal - 1)`. If any place in
`S` has an infinite residue field, both sides are `0`. -/
theorem natCard_pi_GL_residueField_adicCompletionIntegers_of_unique
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {n : Type*} [Unique n] [Fintype n] [DecidableEq n] (S : Finset (HeightOneSpectrum R)) :
    Nat.card ((w : S) → GL n (IsLocalRing.ResidueField (w.val.adicCompletionIntegers K))) =
      ∏ w ∈ S, (Ideal.absNorm w.asIdeal - 1) := by
  simp only [Nat.card_pi, natCard_GL_of_unique,
    HeightOneSpectrum.natCard_residueField_adicCompletionIntegers_eq_absNorm]
  exact Finset.prod_coe_sort S fun w ↦ Ideal.absNorm w.asIdeal - 1

end TauCeti
