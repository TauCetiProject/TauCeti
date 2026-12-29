/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.RepresentationTheory.Smooth.Invariants.Inflation
public import TauCeti.RepresentationTheory.Smooth.Res.Exact
import TauCeti.Algebra.Homology.DerivedCategory.Adjunction

/-!
# Full faithfulness of derived inflation

For an open quotient homomorphism with compact kernel of invertible pro-order, averaging makes
the invariants under the kernel left adjoint to inflation. Both functors are exact, and inflation
is fully faithful. Thus inflation induces a fully faithful functor on derived categories.
-/

public section

open CategoryTheory CategoryTheory.Limits Representation

namespace TauCeti.SmoothRep

universe w u v v' w₁ w₂

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {Q : Type v'} [Group Q] [TopologicalSpace Q] {φ : G →ₜ* Q}
  (hφ : IsOpenQuotientMap φ) [CompactSpace (φ : G →* Q).ker]
  (hU : HasUnitProOrder A (φ : G →* Q).ker)

/-- **Inflation is fully faithful on derived categories** if the kernel is compact of invertible
pro-order in `A`. -/
noncomputable def fullyFaithfulMapDerivedCategoryResFunctor [SeparatelyContinuousMul Q]
    [HasDerivedCategory.{w₁} (SmoothRep.{w} A G)] [HasDerivedCategory.{w₂} (SmoothRep.{w} A Q)] :
    (resFunctor.{w} A φ).mapDerivedCategory.FullyFaithful :=
  haveI := preservesFiniteColimits_kerInvariantsFunctor.{w} hφ hU
  haveI := full_resFunctor.{w} (A := A) φ hφ.surjective
  (kerInvariantsResAdjunction hφ hU).fullyFaithfulMapDerivedCategory

end TauCeti.SmoothRep
