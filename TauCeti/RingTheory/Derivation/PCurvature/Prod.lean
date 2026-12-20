/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Prod
public import TauCeti.RingTheory.Derivation.PCurvature.Basic

/-!
# `p`-curvature of direct sums of connections

For connections `c₁ : ModuleConnection (KaehlerDifferential.D R A) M` and
`c₂ : ModuleConnection (KaehlerDifferential.D R A) N` in exponential characteristic `p`,
the `p`-curvature of `c₁.prod c₂` acts componentwise:

`(c₁.prod c₂).pCurvature p D (m, n) = (c₁.pCurvature p D m, c₂.pCurvature p D n)`.

## Main results

* `TauCeti.ModuleConnection.pCurvature_prod_apply`: componentwise formula for
  `(c₁.prod c₂).pCurvature`.
* `TauCeti.ModuleConnection.pCurvature_prod`:
  `(c₁.prod c₂).pCurvature p D = (c₁.pCurvature p D).prodMap (c₂.pCurvature p D)`.
-/

public section

open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- The `p`-curvature of `c₁.prod c₂` acts componentwise. -/
@[simp↓]
theorem pCurvature_prod_apply (c₁ : ModuleConnection (KaehlerDifferential.D R A) M)
    (c₂ : ModuleConnection (KaehlerDifferential.D R A) N) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) (x : M × N) :
    (c₁.prod c₂).pCurvature p D x = (c₁.pCurvature p D x.1, c₂.pCurvature p D x.2) := by
  ext
  · exact ((isHorizontal_fst c₁ c₂).pCurvature p D x).symm
  · exact ((isHorizontal_snd c₁ c₂).pCurvature p D x).symm

/-- The `p`-curvature of `c₁.prod c₂` is the product map of the individual `p`-curvatures. -/
theorem pCurvature_prod (c₁ : ModuleConnection (KaehlerDifferential.D R A) M)
    (c₂ : ModuleConnection (KaehlerDifferential.D R A) N) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) :
    (c₁.prod c₂).pCurvature p D = (c₁.pCurvature p D).prodMap (c₂.pCurvature p D) :=
  LinearMap.ext fun x ↦ pCurvature_prod_apply c₁ c₂ p D x

end TauCeti.ModuleConnection
