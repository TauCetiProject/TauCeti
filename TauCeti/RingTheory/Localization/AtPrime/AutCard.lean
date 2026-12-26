/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.RingTheory.Localization.Module
import TauCeti.Algebra.Module.Equiv.AutCongr

/-!
# Automorphisms of products of cyclic modules and localization

Let `p` be a maximal ideal of a commutative ring `R`, and `Rₚ` the localization of `R` at `p`, with
maximal ideal `𝔪`. The quotients `R ⧸ p ^ n` and `Rₚ ⧸ 𝔪 ^ n` are isomorphic, and every `R`-linear
map between `Rₚ`-modules is `Rₚ`-linear. So the `R`-module `∏ i, R ⧸ p ^ e i` has as many
automorphisms as the `Rₚ`-module `∏ i, Rₚ ⧸ 𝔪 ^ e i`. This reduces counts of automorphisms of
`p`-primary torsion modules to the local case.

## Main result

* `IsLocalization.AtPrime.natCard_linearEquiv_pi_quotient_pow`: the two automorphism groups have the
  same number of elements.
-/

public section

open IsLocalRing

/-- Let `Rₚ` be the localization of `R` at a maximal ideal `p`, with maximal ideal `𝔪`. For every
family `e` of exponents, the `R`-module `∏ i, R ⧸ p ^ e i` has as many automorphisms as the
`Rₚ`-module `∏ i, Rₚ ⧸ 𝔪 ^ e i`. -/
theorem IsLocalization.AtPrime.natCard_linearEquiv_pi_quotient_pow {R : Type*} [CommRing R]
    (p : Ideal R) [p.IsMaximal] (Rₚ : Type*) [CommRing Rₚ] [Algebra R Rₚ]
    [IsLocalization.AtPrime Rₚ p] [IsLocalRing Rₚ] {ι : Type*} (e : ι → ℕ) :
    Nat.card ((Π i, R ⧸ p ^ e i) ≃ₗ[R] Π i, R ⧸ p ^ e i) =
      Nat.card ((Π i, Rₚ ⧸ maximalIdeal Rₚ ^ e i) ≃ₗ[Rₚ] Π i, Rₚ ⧸ maximalIdeal Rₚ ^ e i) := by
  let f : (Π i, R ⧸ p ^ e i) ≃ₗ[R] Π i, Rₚ ⧸ maximalIdeal Rₚ ^ e i :=
    .piCongrRight fun i ↦ (equivQuotMaximalIdealPow p Rₚ (e i)).toLinearEquiv
  exact Nat.card_congr <|
    f.autCongr.toEquiv.trans (LinearEquiv.extendScalarsOfIsLocalizationEquiv p.primeCompl Rₚ)
