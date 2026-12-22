/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.Limits
public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Continuous cochains into inverse limits

Over any topological group, the canonical homogeneous continuous cochain functor preserves
limits of diagrams whose object type is small in the carrier universe `max v w` of its
representations, with no restriction on the morphism universe. In particular, continuous
cochains into an inverse limit are the inverse limit of continuous cochains, with the comparison
commuting with projections and differentials. The instance
`homogeneousCochainsFunctorCompForget_preservesLimitsOfSize` gives the same preservation after
forgetting the cochain topologies, under the same size bound.
Use `CategoryTheory.Limits.preservesLimitIso` for the comparison and
`CategoryTheory.Limits.preservesLimitIso_hom_π` for its projections.

This is the cochain comparison underlying the inverse-limit discussion in K. Rubin,
*Euler Systems*, Appendix B, §2. We use Mathlib's homogeneous cochains, constructed by iterated
coinduction and invariants, and preservation of limits by compact-open mapping spaces.
The degree functors of the coinduced resolution, packaged as `TopRep.resolutionFunctor`,
preserve limits of diagrams whose object type is small in their carrier universe `max v w`,
the maximum of the group and caller carrier universes, again with no restriction on the
morphism universe.
-/

public section

noncomputable section

open CategoryTheory Limits TopRep

universe u v w t₁ t₂ w₁ w₂

namespace TopRep

variable (R : Type u) [Ring R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Each degree of the coinduced resolution preserves limits of diagrams whose object type
is small in the carrier universe `max v w`, with no restriction on the morphism universe. -/
instance resolutionFunctor_preservesLimitsOfSize [UnivLE.{t₂, max v w}] (n : ℕ) :
    PreservesLimitsOfSize.{t₁, t₂} (resolutionFunctor.{u, v, w} R G n) := by
  induction n with
  | zero =>
    have e : 𝟭 (TopRep.{max v w} R G) ≅ resolutionFunctor R G 0 :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
        -- In degree zero the resolution and its map are the original representation and map.
        change f ≫ 𝟙 _ = 𝟙 _ ≫ f
        simp only [Category.comp_id, Category.id_comp])
    exact preservesLimits_of_natIso e
  | succ n ih =>
    have := ih
    have e : resolutionFunctor R G n ⋙ coind₁Functor R G ≅
        resolutionFunctor R G (n + 1) :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
        -- The successor resolution map is the coinduction of the previous one, by definition.
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
    exact preservesLimits_of_natIso e

end TopRep

namespace TauCeti.ContinuousCohomology

open _root_.ContinuousCohomology (homogeneousCochainsFunctor)

variable (R : Type u) [Ring R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Canonical homogeneous continuous cochains preserve limits of diagrams whose object type
is small in the carrier universe `max v w`, with no restriction on the morphism universe. -/
instance homogeneousCochainsFunctor_preservesLimitsOfSize [UnivLE.{w₂, max v w}] :
    PreservesLimitsOfSize.{w₁, w₂} (homogeneousCochainsFunctor.{u, v, w} R G) where
  preservesLimitsOfShape {J} _ := HomologicalComplex.preservesLimitsOfShape_of_eval _ fun n ↦ by
    -- Degree `n` of the cochains is, by definition, the invariants of degree `n + 1` of the
    -- coinduced resolution.
    change PreservesLimitsOfShape J (resolutionFunctor R G (n + 1) ⋙ invariantsFunctor R G)
    infer_instance

/-- Canonical homogeneous continuous cochains preserve small limits. -/
instance homogeneousCochainsFunctor_preservesLimits :
    PreservesLimits (homogeneousCochainsFunctor.{u, v, w} R G) :=
  homogeneousCochainsFunctor_preservesLimitsOfSize R G

/-- After forgetting their topologies, continuous cochains preserve limits of diagrams whose
object type is small in the carrier universe `max v w`, with no restriction on the morphism
universe. -/
instance homogeneousCochainsFunctorCompForget_preservesLimitsOfSize [UnivLE.{w₂, max v w}] :
    PreservesLimitsOfSize.{w₁, w₂} (homogeneousCochainsFunctor.{u, v, w} R G ⋙
      (forget₂ (TopModuleCat.{max v w} R) (ModuleCat.{max v w} R)).mapHomologicalComplex
        (ComplexShape.up ℕ)) where
  preservesLimitsOfShape {J} _ := by
    let : HasLimitsOfSize.{w₁, w₂} (ModuleCat.{max v w} R) := ModuleCat.hasLimitsOfSize
    apply HomologicalComplex.preservesLimitsOfShape_of_eval
    intro n
    -- Evaluation of a mapped complex is definitionally evaluation followed by the module functor.
    change PreservesLimitsOfShape J
      ((homogeneousCochainsFunctor R G ⋙ HomologicalComplex.eval _ _ n) ⋙
        forget₂ (TopModuleCat.{max v w} R) (ModuleCat.{max v w} R))
    infer_instance

end TauCeti.ContinuousCohomology
