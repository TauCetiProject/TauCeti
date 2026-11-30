/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits
public import TauCeti.Topology.Algebra.Category.ProfiniteGrp.CofilteredLimit
public import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup

/-!
# Morphisms into a profinite group as a limit

A profinite group `H` is the limit of its finite quotients `H ⧸ N` over the open normal subgroups
`N` (`ProfiniteGrp.isLimitCone`). Its finite quotients are finite, and continuous homomorphisms
from a profinite group `X` into `H` are the compatible families of continuous homomorphisms from
`X` into the quotients `H ⧸ N`. Dually, by compactness, a continuous homomorphism from `H` to a
finite group factors through one of these quotients.

## Main definitions

* `ProfiniteGrp.homLimitIso X H`: the bijection
  `(X ⟶ H) ≅ lim_N (X ⟶ H ⧸ N)`.

## Main results

* `ProfiniteGrp.exists_proj_comp_eq`: a continuous homomorphism to a finite group factors through
  a finite quotient.
* `ProfiniteGrp.hom_ext_proj`: morphisms into `H` agreeing on every finite quotient are equal.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe u

namespace ProfiniteGrp

/-- The quotient of a profinite group by an open normal subgroup is finite. -/
instance (H : ProfiniteGrp.{u}) (N : OpenNormalSubgroup H) : Finite (H.diagram.obj N) :=
  (H.toFiniteQuotientFunctor.obj N).isFinite

/-- Every continuous homomorphism from a profinite group to a finite group factors through one
of its finite quotients. -/
theorem exists_proj_comp_eq {H A : ProfiniteGrp.{u}} [Finite A] (φ : H ⟶ A) :
    ∃ (N : OpenNormalSubgroup H) (g : H.diagram.obj N ⟶ A), proj N ≫ g = φ := by
  obtain ⟨N, g, hg⟩ := exists_comp_eq_of_isLimit.{u, u} H.isLimitCone φ.hom
  exact ⟨N, ConcreteCategory.ofHom g, hom_ext hg⟩

/-- Continuous homomorphisms into a profinite group are determined by their composites with the
projections to its finite quotients. -/
theorem hom_ext_proj {X H : ProfiniteGrp.{u}} {f g : X ⟶ H}
    (h : ∀ N : OpenNormalSubgroup H, f ≫ proj N = g ≫ proj N) : f = g :=
  H.isLimitCone.hom_ext h

/-- Continuous homomorphisms from a profinite group `X` into a profinite group `H` are the
compatible families of continuous homomorphisms from `X` into the finite quotients of `H`. -/
def homLimitIso (X H : ProfiniteGrp.{u}) :
    (X ⟶ H) ≅ Limits.limit (H.diagram ⋙ coyoneda.obj (op X)) :=
  (isLimitOfPreserves (coyoneda.obj (op X)) H.isLimitCone).conePointUniqueUpToIso
    (Limits.limit.isLimit _)

/-- The coordinate of `homLimitIso X H` at an open normal subgroup `N` of `H` is composition with
the projection `H → H ⧸ N`. -/
@[reassoc]
theorem homLimitIso_hom_π (X H : ProfiniteGrp.{u}) (N : OpenNormalSubgroup H) :
    (homLimitIso X H).hom ≫ Limits.limit.π _ N = (coyoneda.obj (op X)).map (proj N) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ N

end ProfiniteGrp
