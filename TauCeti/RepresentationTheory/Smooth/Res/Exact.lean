/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.RepresentationTheory.Smooth.Abelian
public import TauCeti.RepresentationTheory.Smooth.Colimits
public import TauCeti.RepresentationTheory.Smooth.Res
import TauCeti.CategoryTheory.Linear.LinearFunctor
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Exactness of restriction of smooth representations

Let `φ : H →ₜ* G` be a continuous homomorphism of topological groups. Restriction along `φ` keeps
the underlying modules and linear maps, on which kernels, cokernels and colimits of smooth
representations are computed. So the functor `TauCeti.SmoothRep.resFunctor A φ` is additive and
`A`-linear, and it preserves finite limits and all colimits. In particular it is exact: it preserves
homology by Mathlib's instance `CategoryTheory.Functor.preservesHomologyOfExact`.

Each statement follows from the one for Mathlib's functor `Rep.resFunctor`, because the inclusion of
the smooth representations into all representations is fully faithful and commutes with restriction
(`TauCeti.SmoothRep.resFunctor_comp_ι`).

## Main results

* `TauCeti.SmoothRep.additive_resFunctor`, `TauCeti.SmoothRep.linear_resFunctor`: restriction is
  additive and `A`-linear.
* `TauCeti.SmoothRep.preservesFiniteLimits_resFunctor`: restriction is left exact.
* `TauCeti.SmoothRep.preservesColimitsOfSize_resFunctor`,
  `TauCeti.SmoothRep.preservesFiniteColimits_resFunctor`: restriction preserves colimits.
-/

public section

open CategoryTheory Limits

namespace TauCeti.SmoothRep

universe w u v₁ v₂

variable {G : Type v₁} {H : Type v₂} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- **Restriction of smooth representations is additive.** -/
instance additive_resFunctor (A : Type u) [Semiring A] (φ : H →ₜ* G) :
    (resFunctor.{w} A φ).Additive :=
  have : (resFunctor.{w} A φ ⋙ ι A H).Additive := by
    rw [resFunctor_comp_ι]
    infer_instance
  Functor.additive_of_comp_faithful _ (ι A H)

/-- **Restriction of smooth representations is `A`-linear.** -/
instance linear_resFunctor (A : Type u) [CommSemiring A] (φ : H →ₜ* G) :
    (resFunctor.{w} A φ).Linear A :=
  have : (resFunctor.{w} A φ ⋙ ι A H).Linear A := by
    rw [resFunctor_comp_ι]
    infer_instance
  Functor.linear_of_comp_faithful A _ (ι A H)

variable (A : Type u) [Ring A] (φ : H →ₜ* G)

/-- **Restriction of smooth representations is left exact.** -/
instance preservesFiniteLimits_resFunctor : PreservesFiniteLimits (resFunctor.{w} A φ) :=
  have : PreservesFiniteLimits (Rep.resFunctor.{w} (k := A) (φ : H →* G)) :=
    PreservesLimitsOfSize.preservesFiniteLimits _
  -- `resFunctor A φ` is defined as `ObjectProperty.lift` of restriction of all representations.
  inferInstanceAs (PreservesFiniteLimits (ObjectProperty.lift _ (ι A G ⋙ _) _))

variable [SeparatelyContinuousMul G]

/-- **Restriction of smooth representations preserves colimits.** -/
instance preservesColimitsOfSize_resFunctor :
    PreservesColimitsOfSize.{w, w} (resFunctor.{w} A φ) where
  -- As above, `resFunctor A φ` is by definition a lift.
  preservesColimitsOfShape :=
    inferInstanceAs (PreservesColimitsOfShape _ (ObjectProperty.lift _ (ι A G ⋙ _) _))

/-- **Restriction of smooth representations is right exact.** -/
instance preservesFiniteColimits_resFunctor : PreservesFiniteColimits (resFunctor.{w} A φ) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

end TauCeti.SmoothRep
