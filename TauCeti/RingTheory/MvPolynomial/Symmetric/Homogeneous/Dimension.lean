/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous.Dimension

/-!
# Finite free symmetric homogeneous pieces

For a positive common variable degree, the symmetric pieces have Laurent-series support.
-/

public section

open MvPolynomial

namespace TauCeti

section LaurentSeriesSupport

variable {σ : Type*} [Finite σ] (R : Type*) [CommRing R] {c : ℤ}

/-- For a common positive degree of finitely many variables, the symmetric polynomials of each
degree form a finite free module, and there are none in negative degree. -/
theorem hasLaurentSeriesSupport_symmetricWeightedHomogeneousSubmodule (hc : 0 < c) :
    HasLaurentSeriesSupport R fun d ↦ symmetricWeightedHomogeneousSubmodule σ R c d :=
  HasLaurentSeriesSupport.of_const_mul (R := R) hc _
    (symmetricWeightedHomogeneousSubmodule_const_mul hc.ne')
    fun _ ↦ symmetricWeightedHomogeneousSubmodule_const_eq_bot

end LaurentSeriesSupport

end TauCeti
