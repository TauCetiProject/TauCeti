/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
public import TauCeti.RepresentationTheory.Smooth.Abelian
public import TauCeti.RepresentationTheory.Smooth.DiscreteComparison
public import TauCeti.RepresentationTheory.Smooth.Induction
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.RepresentationTheory.Smooth.Induction.DiscreteComparison
import TauCeti.RepresentationTheory.Smooth.Induction.Exact
import TauCeti.RepresentationTheory.Smooth.Projective
import TauCeti.RepresentationTheory.Smooth.Res.Exact

/-!
# Vanishing of `Ext` into smoothly induced representations

Let `H` be a subgroup of `G` for which smooth induction is exact. By Frobenius reciprocity,
`Extⁿ(X, Ind_H^G Y)` vanishes for `n > 0` when the restriction of `X` to `H` is projective. For the
trivial subgroup and the trivial representation on a commutative ring `A` this says that
representations induced from the trivial subgroup are acyclic for `Hom_G(A, -)`, that is, for the
invariants.

## Main results

* `Subgroup.subsingleton_ext_indFunctor`: the vanishing for a subgroup `H` whose smooth
  induction preserves homology, and for `X` with projective restriction to `H`.
* `TauCeti.SmoothRep.subsingleton_ext_trivial_indFunctor_bot`: representations induced from the
  trivial subgroup have no higher `Ext` from the trivial representation on `A`.
* `TauCeti.SmoothRep.subsingleton_ext_trivial_coind₁`: for `G` compact and `A` discrete, the same
  for the representations `C(G, X)` with `X` smooth and discrete.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.3.7)
  (acyclicity of induced modules).
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Representation

universe w w' u v t

namespace TauCeti.SmoothRep

variable {G : Type v} [Group G] [TopologicalSpace G] {A : Type u} [CommRing A]

/-- **`Ext` into a smoothly induced representation vanishes** in positive degrees when smooth
induction from the subgroup `H` preserves homology and the restriction of the first argument to `H`
is projective. -/
theorem _root_.Subgroup.subsingleton_ext_indFunctor [SeparatelyContinuousMul G] (H : Subgroup G)
    [(indFunctor.{u, v, w'} A H).PreservesHomology]
    [HasExt.{w} (SmoothRep.{max v w'} A G)] (X : SmoothRep.{max v w'} A G)
    [Projective ((resFunctor.{max v w'} A
      (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj X)]
    (Y : SmoothRep.{max v w'} A H) (n : ℕ) :
    Subsingleton (Ext.{w} X ((indFunctor.{u, v, w'} A H).obj Y) (n + 1)) := by
  let := HasExt.standard (SmoothRep.{max v w'} A H)
  have := Functor.preservesFiniteLimits_of_preservesHomology (indFunctor.{u, v, w'} A H)
  have := Functor.preservesFiniteColimits_of_preservesHomology (indFunctor.{u, v, w'} A H)
  have := Ext.subsingleton_of_projective ((resFunctor.{max v w'} A
    (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj X) Y n
  exact (resIndAdjunction.{u, v, w'} A H).extEquiv.symm.toEquiv.subsingleton

variable [SeparatelyContinuousMul G] [HasExt.{w} (SmoothRep.{max u v t} A G)]

/-- A representation that is smoothly induced from the trivial subgroup is acyclic for the trivial
representation on `A`. The copy `ULift A` of `A` places the trivial representation in the universe
of the induced one. -/
theorem subsingleton_ext_trivial_indFunctor_bot
    (Y : SmoothRep.{max u v t} A (⊥ : Subgroup G)) (n : ℕ) :
    Subsingleton (Ext.{w} (of (trivial A G (ULift.{max v t} A)))
      ((indFunctor.{u, v, max u t} A (⊥ : Subgroup G)).obj Y) (n + 1)) := by
  have : Projective ((resFunctor.{max u v t} A
      (⟨(⊥ : Subgroup G).subtype, continuous_subtypeVal⟩ : (⊥ : Subgroup G) →ₜ* G)).obj
        (of (trivial A G (ULift.{max v t} A)))) :=
    -- Restriction keeps the module, and the trivial action composed with the inclusion
    -- is trivial by definition.
    projective_trivial (A := A) (G := (⊥ : Subgroup G)) hasUnitProOrder_of_subsingleton
  exact (⊥ : Subgroup G).subsingleton_ext_indFunctor.{w, max u t, u, v} _ Y n

/-- For a compact group `G` and a smooth discrete representation `X`, the smooth representation
`C(G, X)` is acyclic for the trivial representation on `A`. -/
theorem subsingleton_ext_trivial_coind₁ [IsTopologicalGroup G] [TopologicalSpace A]
    [DiscreteTopology A] [CompactSpace G]
    (X : SmoothDiscreteTopRep.{u, v, max u v t} A G) (n : ℕ) :
    Subsingleton (Ext.{w} (of (trivial A G (ULift.{max v t} A)))
      ((equivSmoothDiscreteTopRep A G).inverse.obj ⟨X.obj.coind₁, X.property.coind₁⟩) (n + 1)) := by
  have := subsingleton_ext_trivial_indFunctor_bot.{w, u, v, t} ((resFunctor.{max u v t} A
    (⟨(⊥ : Subgroup G).subtype, continuous_subtypeVal⟩ : (⊥ : Subgroup G) →ₜ* G)).obj
      ((equivSmoothDiscreteTopRep A G).inverse.obj X)) n
  exact (extAddEquivOfIso (Iso.refl _)
    (coind₁IsoIndFunctorBot.{u, v, max u t} X) (n + 1)).toEquiv.subsingleton

end TauCeti.SmoothRep
