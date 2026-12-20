/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PCurvature.Basic

/-!
# Vanishing of the `p`-curvature of the trivial connection

For a commutative `R`-algebra `A` of exponential characteristic `p`, the canonical connection
`(KaehlerDifferential.D R A).moduleConnection` on `A` has covariant derivative
`evalDerivation D = D.toLinearMap` (`evalDerivation_moduleConnection`), so its `p`-curvature
`(∇_D)^p - ∇_{D^[p]}` vanishes identically.

## Main results

* `TauCeti.ModuleConnection.pCurvature_moduleConnection`:
  `(KaehlerDifferential.D R A).moduleConnection.pCurvature p D = 0`.
-/

public section

namespace TauCeti.ModuleConnection

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The canonical connection `(A, d)` on the scalar module has vanishing `p`-curvature. -/
@[simp]
theorem pCurvature_moduleConnection (p : ℕ) [ExpChar A p] (D : Derivation R A A) :
    (KaehlerDifferential.D R A).moduleConnection.pCurvature p D = 0 := by
  ext
  simp [pCurvature_apply, ← Derivation.toLinearMap_pPow]

end TauCeti.ModuleConnection
