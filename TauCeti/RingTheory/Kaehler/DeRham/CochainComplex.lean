/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.RingTheory.Kaehler.DeRham.Basic

/-!
# The algebraic de Rham complex as a cochain complex of modules

For a tower of commutative rings `k → R → S`, this file packages the algebraic de Rham complex of
`S` over `R` as a `ℤ`-graded cochain complex of `k`-modules.

## Main definitions

* `TauCeti.KaehlerDeRham.cochainComplexRestrictScalars`: the de Rham complex of `S` over `R` as a
  complex of `k`-modules.
-/

public section

noncomputable section

open TauCeti TauCeti.KaehlerDeRham

universe uk uR u

variable (k : Type uk) (R : Type uR) (S : Type u) [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- The algebraic de Rham complex of `S` over `R`, as a complex of `k`-modules. The elements of its
terms are described by `TauCeti.gradedCochainComplexXEquiv`. -/
abbrev TauCeti.KaehlerDeRham.cochainComplexRestrictScalars : CochainComplex (ModuleCat.{u} k) ℤ :=
  gradedCochainComplex
    (fun p ↦ (ExteriorAlgebra.restrictScalarsIntegerGrading R S Ω[S⁄R] p).restrictScalars k)
    ((extDeriv R S).restrictScalars k)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ (isDGAlgebra R S).map_mem hx)
    fun _ x ↦ extDeriv_extDeriv x.val

end
