/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Homology.In.Bounded
public import TauCeti.CategoryTheory.Abelian.SerreClass.Noetherian
public import TauCeti.RepresentationTheory.Smooth.CompactGeneration
import TauCeti.CategoryTheory.ObjectProperty.Retract

/-!
# Noetherian cohomology of compact complexes of smooth representations

For the finiteness argument in Fargues and Scholze, *Geometrization of the local Langlands
correspondence*, Theorem IX.3.1, the relevant finiteness is in the category of smooth
representations. The permutation representations used as generators can have infinite rank
over the coefficient ring.
-/

public section

open CategoryTheory Representation DerivedCategory

universe u v

namespace TauCeti.SmoothRep

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [HasDerivedCategory.{max u v} (SmoothRep.{max u v} A G)]

/-- Suppose every open subgroup contains a member of a family of compact open subgroups
of invertible pro-order. If the permutation representations on their cosets are Noetherian,
then every compact complex of smooth representations is bounded with Noetherian cohomology. -/
theorem bounded_inf_homologyIn_of_isCompactForCoproducts {𝒦 : Set (OpenSubgroup G)}
    (h𝒦 : ∀ U : OpenSubgroup G, ∃ K ∈ 𝒦, K ≤ U) (hc : ∀ K ∈ 𝒦, IsCompact (K : Set G))
    (hU : ∀ K ∈ 𝒦, HasUnitProOrder A K)
    (hN : ∀ K ∈ 𝒦, IsNoetherianObject
      (SmoothRep.of.{max u v} (ofMulAction A G (G ⧸ (K : Subgroup G)))))
    {X : DerivedCategory (SmoothRep.{max u v} A G)} (hX : IsCompactForCoproducts X) :
    (TStructure.t.bounded ⊓ homologyIn isNoetherianObject) X := by
  have h := (isCompactForCoproducts_iff_triangEnvelope_ofMulAction_quotient h𝒦 hc hU X).1 hX
  refine triangEnvelope_map_singleFunctor_le_bounded_inf_homologyIn ?_ 0 X h
  exact (ObjectProperty.ofObj_le_iff _ _).2 fun K ↦
    (isNoetherianObject.is_iff _).1 (hN K K.property)

end TauCeti.SmoothRep
