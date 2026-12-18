/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Iso
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.RepresentationTheory.FDRep.Equivalence
public import TauCeti.RepresentationTheory.GrothendieckGroup.FDRep
import TauCeti.RepresentationTheory.OfModule

/-!
# Exactness of the representation/module equivalence

For a finite monoid `G` and a commutative ring `k`, the equivalence
`TauCeti.fdRepEquivalence : FDRep k G ≌ FGModuleCat k[G]` of
`TauCeti.RepresentationTheory.FDRep.Equivalence` identifies, when `k` is Noetherian, the abelian
exact structure on finite representations with the exact structure of finitely generated
group-algebra modules, and is the bridge between categorical representation theory and
`G₀(k[G])`.

## Main definitions

* `TauCeti.isConflationExact_fdRepEquivalence_functor` and
  `TauCeti.isConflationExact_fdRepEquivalence_inverse`: the equivalence preserves the chosen exact
  structures in both directions.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable (k G : Type u) [CommRing k] [Monoid G] [Finite G]

section Noetherian

variable [IsNoetherianRing k]

local instance : IsNoetherianRing k[G] := IsNoetherianRing.of_finite k k[G]

/-- The forward direction of `fdRepEquivalence` carries short exact sequences of
finite-dimensional representations to conflations of finitely generated group-algebra modules. -/
theorem isConflationExact_fdRepEquivalence_functor :
    (ExactStructure.abelian (FDRep k G)).IsConflationExact
      (finiteModulesExactStructure k[G]) (fdRepEquivalence k G).functor := by
  rw [finiteModulesExactStructure_eq_abelian]
  exact ExactStructure.isConflationExact_abelian (fdRepEquivalence k G).functor

/-- The inverse direction of `fdRepEquivalence` carries conflations of finitely generated
group-algebra modules to short exact sequences of finite-dimensional representations. -/
theorem isConflationExact_fdRepEquivalence_inverse :
    (finiteModulesExactStructure k[G]).IsConflationExact
      (ExactStructure.abelian (FDRep k G)) (fdRepEquivalence k G).inverse := by
  rw [finiteModulesExactStructure_eq_abelian]
  exact ExactStructure.isConflationExact_abelian (fdRepEquivalence k G).inverse

end Noetherian

end TauCeti
