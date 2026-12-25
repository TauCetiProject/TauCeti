/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.LinearAlgebra.Dimension.Prod

/-!
# Stalk ranks of products

At a prime where the localization of the product of two modules has finite rank, the rank of the
product is at least the sum of the ranks of the factors
(`PrimeSpectrum.rankAtStalk_add_le_rankAtStalk_prod`). The modules need not be flat or finite.
-/

public section

open Module

namespace PrimeSpectrum

/-- At a prime where the localization of `N × N'` has finite rank, the rank of `N × N'` is at least
the sum of the ranks of `N` and `N'`. For finite `N` and `N'` the hypothesis on the rank is found
automatically; if they are also flat, the two sides are equal, by `Module.rankAtStalk_prod`. -/
theorem rankAtStalk_add_le_rankAtStalk_prod {R N N' : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] (p : PrimeSpectrum R)
    (h : Module.rank (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl (N × N')) < Cardinal.aleph0 := by
        exact Module.rank_lt_aleph0 _ _) :
    rankAtStalk N p + rankAtStalk N' p ≤ rankAtStalk (N × N') p := by
  let A := Localization.AtPrime p.asIdeal
  let e : LocalizedModule p.asIdeal.primeCompl (N × N') ≃ₗ[A]
      LocalizedModule p.asIdeal.primeCompl N × LocalizedModule p.asIdeal.primeCompl N' :=
    (IsLocalizedModule.iso p.asIdeal.primeCompl
      ((LocalizedModule.mkLinearMap p.asIdeal.primeCompl N).prodMap
        (LocalizedModule.mkLinearMap p.asIdeal.primeCompl N'))).extendScalarsOfIsLocalization
      p.asIdeal.primeCompl A
  rw [e.rank_eq] at h
  exact (finrank_add_finrank_le_finrank_prod h).trans_eq e.finrank_eq.symm

end PrimeSpectrum
