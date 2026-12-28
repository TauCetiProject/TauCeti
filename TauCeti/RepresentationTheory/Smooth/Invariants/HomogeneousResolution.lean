/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
public import TauCeti.RepresentationTheory.Smooth.HomogeneousResolution
public import TauCeti.RepresentationTheory.Smooth.Invariants.Representable

/-!
# Homogeneous cochains as morphisms into the homogeneous resolution

Let `G` be a compact topological group, `A` a discrete commutative ring and `V` a smooth
representation of `G` over `A`. The homogeneous cochains that define the continuous cohomology of
the discrete module `V` are the invariants of the homogeneous resolution of `V`. This file states
this as an `A`-linear equivalence with the morphisms from the trivial representation on `A` to the
homogeneous resolution, so that a computation with cochains can use the category of smooth
representations.

## Main definitions

Under the hypotheses above:

* `TauCeti.SmoothRep.homogeneousCochainsEquivHom V n`: the homogeneous `n`-cochains of `V` as
  morphisms from the trivial representation to the term of degree `n` of the homogeneous resolution
  `(TauCeti.SmoothRep.homogeneousResolutionFunctor A G).obj V`.

## Main results

Under the same hypotheses:

* `TauCeti.SmoothRep.homogeneousCochainsEquivHom_comp_d`: the equivalence commutes with the
  differentials.
* `TauCeti.SmoothRep.homogeneousCochainsEquivHom_comp_map`: the equivalence is natural in `V`.
* `TauCeti.SmoothRep.homogeneousCochainsEquivHom_iCycles_degreeZeroCocycle`: in degree zero, the
  constant cocycle of an invariant vector `v` gives the morphism of `v` followed by the
  augmentation.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §2
  (homogeneous cochains and the standard resolution).
-/

public section

open CategoryTheory Representation

universe u v t

namespace TauCeti.SmoothRep

variable {A : Type u} [CommRing A] [TopologicalSpace A] [DiscreteTopology A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- `V` with the discrete topology, as a smooth discrete topological representation. -/
local notation "δ" V:max => Functor.obj (Equivalence.functor (equivSmoothDiscreteTopRep A G)) V

/-- The homogeneous cochains of degree `n` are the invariants of the term of degree `n` of the
homogeneous resolution of `V`. The equivalence is the identity: `TopRep.homogeneousCochains` applies
the invariants functor to each term `TopRep.resolutionX (δ V).obj (n + 1)`, and by
`homogeneousResolutionFunctor_obj_X` this term has the elements and the action of the term of the
homogeneous resolution. All later steps go between the two complexes by this equivalence. -/
private noncomputable def cochainsEquivInvariants (V : SmoothRep.{max u v t} A G) (n : ℕ) :
    (TopRep.homogeneousCochains (δ V).obj).X n ≃ₗ[A]
      (((homogeneousResolutionFunctor.{u, v, max u t} A G).obj V).X n).obj.ρ.invariants :=
  LinearEquiv.refl A
    (((homogeneousResolutionFunctor.{u, v, max u t} A G).obj V).X n).obj.ρ.invariants

/-- **Homogeneous cochains are morphisms into the homogeneous resolution.** The homogeneous
`n`-cochains of the discrete module `V` are the invariants of the term of degree `n` of the
homogeneous resolution of `V`, that is, the morphisms from the trivial representation on `A` to
this term. -/
noncomputable def homogeneousCochainsEquivHom (V : SmoothRep.{max u v t} A G) (n : ℕ) :
    (TopRep.homogeneousCochains (δ V).obj).X n ≃ₗ[A]
      (of (trivial A G (ULift.{max v t} A)) ⟶
        ((homogeneousResolutionFunctor.{u, v, max u t} A G).obj V).X n) :=
  (cochainsEquivInvariants.{u, v, t} V n).trans
    (invariantsEquivTrivialHom.{u, v, max v t}
      (((homogeneousResolutionFunctor.{u, v, max u t} A G).obj V).X n))

/-- The morphism of a homogeneous cochain `x` sends `a` to `a • x`. -/
@[simp]
theorem homogeneousCochainsEquivHom_hom_hom_apply (V : SmoothRep.{max u v t} A G) (n : ℕ)
    (x : (TopRep.homogeneousCochains (δ V).obj).X n) (a : ULift.{max v t} A) :
    (dsimp% only [CategoryTheory.Functor.mapHomologicalComplex_obj_X]
      ((homogeneousCochainsEquivHom.{u, v, t} V n x).hom.hom a)) =
      a.down • (x.val : (TopRep.resolutionX (δ V).obj (n + 1)).V) :=
  invariantsEquivTrivialHom_hom_hom_apply.{u, v, max v t} _
    (cochainsEquivInvariants.{u, v, t} V n x) a

/-- The homogeneous cochain of a morphism `f` from the trivial representation is `f 1`. -/
@[simp]
theorem coe_homogeneousCochainsEquivHom_symm_apply (V : SmoothRep.{max u v t} A G) (n : ℕ)
    (f : of (trivial A G (ULift.{max v t} A)) ⟶
      ((homogeneousResolutionFunctor.{u, v, max u t} A G).obj V).X n) :
    (dsimp% only [CategoryTheory.Functor.mapHomologicalComplex_obj_X]
      (((homogeneousCochainsEquivHom.{u, v, t} V n).symm f).val)) =
      f.hom.hom (⟨1⟩ : ULift.{max v t} A) :=
  -- `cochainsEquivInvariants` is the identity
  coe_invariantsEquivTrivialHom_symm_apply.{u, v, max v t} _ f

/-- The equivalence `homogeneousCochainsEquivHom` commutes with the differentials. -/
theorem homogeneousCochainsEquivHom_comp_d (V : SmoothRep.{max u v t} A G) (n : ℕ)
    (x : (TopRep.homogeneousCochains (δ V).obj).X n) :
    homogeneousCochainsEquivHom.{u, v, t} V n x ≫
        ((homogeneousResolutionFunctor.{u, v, max u t} A G).obj V).d n (n + 1) =
      homogeneousCochainsEquivHom.{u, v, t} V (n + 1)
        (((TopRep.homogeneousCochains (δ V).obj).d n (n + 1)).hom x) := by
    let w := cochainsEquivInvariants.{u, v, t} V n x
    let w' := cochainsEquivInvariants.{u, v, t} V (n + 1)
      (((TopRep.homogeneousCochains (δ V).obj).d n (n + 1)).hom x)
    exact invariantsEquivTrivialHom_comp.{u, v, max v t} w
      (((homogeneousResolutionFunctor.{u, v, max u t} A G).obj V).d n (n + 1)) w'
      ((homogeneousResolutionFunctor_obj_d_apply.{u, v, max u t} V n w.val).trans
        (TopRep.homogeneousCochains.d_apply (δ V).obj n x).symm)

/-- The morphism of a homogeneous cocycle is a cocycle of the homogeneous resolution. -/
theorem homogeneousCochainsEquivHom_comp_d_eq_zero (V : SmoothRep.{max u v t} A G) (n : ℕ)
    (x : (TopRep.homogeneousCochains (δ V).obj).X n)
    (hx : ((TopRep.homogeneousCochains (δ V).obj).d n (n + 1)).hom x = 0) :
    homogeneousCochainsEquivHom.{u, v, t} V n x ≫
      ((homogeneousResolutionFunctor.{u, v, max u t} A G).obj V).d n (n + 1) = 0 := by
  rw [homogeneousCochainsEquivHom_comp_d.{u, v, t} V n x, hx, map_zero]

/-- The equivalence `homogeneousCochainsEquivHom` is natural in `V`: composition with
the map of homogeneous resolutions induced by `f` corresponds to the map of homogeneous cochains
induced by `f`. -/
theorem homogeneousCochainsEquivHom_comp_map {V W : SmoothRep.{max u v t} A G} (f : V ⟶ W) (n : ℕ)
    (x : (TopRep.homogeneousCochains (δ V).obj).X n) :
    homogeneousCochainsEquivHom.{u, v, t} V n x ≫
        ((homogeneousResolutionFunctor.{u, v, max u t} A G).map f).f n =
      homogeneousCochainsEquivHom.{u, v, t} W n
        ((((ContinuousCohomology.homogeneousCochainsFunctor A G).map
        ((equivSmoothDiscreteTopRep A G).functor.map f).hom).f n).hom x) :=
  -- a map of homogeneous cochains is the restriction of `resolutionMap` to the invariants, by the
  -- definition of `ContinuousCohomology.homogeneousCochainsFunctor`
  invariantsEquivTrivialHom_comp.{u, v, max v t} _ _ _ (
    homogeneousResolutionFunctor_map_f_apply.{u, v, max u t} f n x.val)

/-- The morphism of the constant `0`-cocycle of an invariant vector `v` is the morphism `a ↦ a • v`
from the trivial representation to `V`, followed by the augmentation. -/
theorem homogeneousCochainsEquivHom_iCycles_degreeZeroCocycle (V : SmoothRep.{max u v t} A G)
    (v : V.obj.ρ.invariants) :
    homogeneousCochainsEquivHom.{u, v, t} V 0 ((TopRep.homogeneousCochains (δ V).obj).iCycles 0
        (TauCeti.ContinuousCohomology.degreeZeroCocycle (δ V).obj v.val v.property)) =
      invariantsEquivTrivialHom.{u, v, max v t} V v ≫ homogeneousResolutionι.{u, v, max u t} V :=
  (invariantsEquivTrivialHom_comp.{u, v, max v t} v (homogeneousResolutionι.{u, v, max u t} V)
    (cochainsEquivInvariants.{u, v, t} V 0 _)
    ((homogeneousResolutionι_apply.{u, v, max u t} V v.val).trans
      (TauCeti.ContinuousCohomology.coe_iCycles_degreeZeroCocycle (X := (δ V).obj)
        v.val v.property).symm)).symm

end TauCeti.SmoothRep
