/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange.Coinvariants
public import TauCeti.RepresentationTheory.Smooth.CoefficientChange
public import TauCeti.RepresentationTheory.Smooth.Coinvariants
public import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Coinvariants of smooth representations commute with scalar extension

Let `N` be a normal subgroup of a topological group `G` and `B` a commutative algebra over the
commutative ring `A`. The functor `V ↦ V_N` from smooth representations of `G` to smooth
representations of `G ⧸ N` commutes with the scalar extension `V ↦ B ⊗_A V`. The comparison
`b ⊗ [v] ↦ [b ⊗ v]` is `Rep.quotientToCoinvariantsExtendScalarsIso`, for which `B` need not be flat
over `A` and the averages over compact subgroups need not exist.

For a parabolic subgroup `P = M ⋉ N` take `G = P`. The unnormalised Jacquet functor
`TauCeti.SmoothRep.jacquetFunctor` is `V ↦ V_N` followed by restriction along `M → P ⧸ N`.

## Main definitions

* `TauCeti.SmoothRep.quotientToCoinvariantsExtendScalarsIso`: the natural isomorphism
  `B ⊗_A V_N ≅ (B ⊗_A V)_N`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.2.
-/

public section

open CategoryTheory

namespace TauCeti

namespace SmoothRep

universe u v w

variable {A : Type u} [CommRing A] (B : Type v) [CommRing B] [Algebra A B] {G : Type*} [Group G]
  [TopologicalSpace G] [SeparatelyContinuousMul G] (N : Subgroup G) [N.Normal]

/-- **Coinvariants of smooth representations commute with scalar extension**: the isomorphisms
`B ⊗_A V_N ≅ (B ⊗_A V)_N` of smooth representations of `G ⧸ N`, natural in the smooth
representation `V` of `G`. -/
noncomputable def quotientToCoinvariantsExtendScalarsIso :
    quotientToCoinvariantsFunctor A N ⋙ extendScalars B ≅
      extendScalars.{w} B ⋙ quotientToCoinvariantsFunctor B N :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _
      ((Rep.quotientToCoinvariantsExtendScalarsIso B N).app V.obj))
    fun f ↦ ObjectProperty.hom_ext _ <|
      (Rep.quotientToCoinvariantsExtendScalarsIso B N).hom.naturality f.hom

/-- The components of the comparison are those of `Rep.quotientToCoinvariantsExtendScalarsIso`,
`b ⊗ [v] ↦ [b ⊗ v]`. -/
@[simp]
theorem quotientToCoinvariantsExtendScalarsIso_hom_app_hom (V : SmoothRep.{max v w} A G) :
    ((quotientToCoinvariantsExtendScalarsIso B N).hom.app V).hom =
      (Rep.quotientToCoinvariantsExtendScalarsIso B N).hom.app V.obj :=
  (rfl)

/-- The inverse components of the comparison are those of
`Rep.quotientToCoinvariantsExtendScalarsIso`, `[b ⊗ v] ↦ b ⊗ [v]`. -/
@[simp]
theorem quotientToCoinvariantsExtendScalarsIso_inv_app_hom (V : SmoothRep.{max v w} A G) :
    ((quotientToCoinvariantsExtendScalarsIso B N).inv.app V).hom =
      (Rep.quotientToCoinvariantsExtendScalarsIso B N).inv.app V.obj :=
  (rfl)

end SmoothRep

end TauCeti
