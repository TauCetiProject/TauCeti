/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.Algebra.Homology.Ext.AcyclicResolution
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Ext
public import TauCeti.RepresentationTheory.Smooth.Invariants.HomogeneousResolution
import TauCeti.Algebra.Homology.Ext.TopModuleResolution
import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
import TauCeti.RepresentationTheory.Smooth.Induction.Ext

/-!
# Derived invariants of smooth representations are continuous cohomology

Let `U` be a compact open subgroup of `G` and `V` a smooth representation of `G` over a commutative
ring `A`. This file identifies the derived `U`-invariants `Extⁿ(A[G ⧸ U], V)`, computed in the
category of smooth representations of `G`, with the continuous cohomology `Hⁿ(U, V)` of `U` with
coefficients in the discrete module `V`. The identification is `A`-linear and natural in `V`.

For the comparison with the group cohomology of a discrete quotient of `U` whose kernel is
compact and has invertible pro-order in `A`, see
`TauCeti.RepresentationTheory.Smooth.Invariants.Ext`.

## Main definitions

* `TauCeti.SmoothRep.extTrivialEquivContinuousCohomology`: for a compact group `G`, the
  isomorphism `Extⁿ(A, V) ≃ₗ[A] Hⁿ(G, V)`.
* `OpenSubgroup.extOfMulActionQuotientEquivContinuousCohomology`: for a compact open subgroup
  `U` of `G`, the isomorphism `Extⁿ(A[G ⧸ U], V) ≃ₗ[A] Hⁿ(U, V)`.

## Main results

* `TauCeti.SmoothRep.subsingleton_ext_trivial_homogeneousResolution`: for a compact group, the terms
  of the homogeneous resolution of `V` are acyclic for the trivial representation. With this,
  `CochainComplex.extMk_surjective` and `CochainComplex.extMk_succ_eq_zero_iff` describe
  `Extⁿ(A, V)` by cocycles and coboundaries.
* `TauCeti.SmoothRep.extTrivialEquivContinuousCohomology_extMk`: the first isomorphism sends the
  class of a homogeneous cocycle, seen as a morphism into the homogeneous resolution, to its class
  in continuous cohomology.
* `OpenSubgroup.extOfMulActionQuotientEquivContinuousCohomology_apply`: the second isomorphism
  is Frobenius reciprocity on `Ext`, followed by the first isomorphism for `U`.
* `TauCeti.SmoothRep.extTrivialEquivContinuousCohomology_comp_mk₀` and
  `OpenSubgroup.extOfMulActionQuotientEquivContinuousCohomology_comp_mk₀`: the two
  isomorphisms are natural in `V`.
* `TauCeti.SmoothRep.coe_zeroIso_hom_extTrivialEquivContinuousCohomology_mk₀` and
  `OpenSubgroup.coe_zeroIso_hom_extOfMulActionQuotientEquivContinuousCohomology_mk₀`: in degree
  zero, where `H⁰` is the module of invariant vectors, the two isomorphisms send a morphism to its
  value at `1 : A` and at the coset `U`.

## Implementation notes

The homogeneous resolution of `V`, whose terms are iterated spaces `C(G, W)` of continuous maps,
is a resolution by smooth representations. A term `C(G, W)` is smoothly induced from the trivial
subgroup, so it is acyclic for the trivial representation. The invariants of the resolution are
Mathlib's homogeneous cochains, by `TauCeti.SmoothRep.homogeneousCochainsEquivHom`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §2
  (the standard resolution) and (1.3.7) (acyclicity of induced modules).
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Representation

universe w w' u v t

namespace TauCeti.SmoothRep

section Resolution

variable {A : Type u} [CommRing A] [TopologicalSpace A] [DiscreteTopology A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- `V` with the discrete topology. An abbreviation, so that the instances and lemmas of the
equivalence apply to it. -/
private abbrev disc (V : SmoothRep.{max u v t} A G) : SmoothDiscreteTopRep.{u, v, max u v t} A G :=
  (equivSmoothDiscreteTopRep A G).functor.obj V

variable [HasExt.{w} (SmoothRep.{max u v t} A G)] (V : SmoothRep.{max u v t} A G) (n : ℕ)

/-- For a compact group, the terms of the homogeneous resolution of `V` are acyclic for the trivial
representation on `A`. This is the acyclicity hypothesis of `CochainComplex.extMk_surjective` and
`CochainComplex.extMk_succ_eq_zero_iff` for this resolution. -/
theorem subsingleton_ext_trivial_homogeneousResolution (j k : ℕ) :
    Subsingleton (Ext.{w} (of (trivial A G (ULift.{max v t} A)))
      (((homogeneousResolutionFunctor.{u, v, max u t} A G).obj V).X j) (k + 1)) :=
  -- by `homogeneousResolutionFunctor_obj_X`, the term in degree `j` is `C(G, -)` of
  -- `resolutionX V j`
  subsingleton_ext_trivial_coind₁.{w, u, v, t}
    ⟨TopRep.resolutionX (disc.{u, v, t} V).obj j, (disc.{u, v, t} V).property.resolutionX j⟩ k

/-- **Continuous cohomology is `Ext` from the trivial representation.** For a compact
topological group `G` and a smooth representation `V` of `G` over `A`, the group `Extⁿ(A, V)` in
smooth representations is the continuous cohomology `Hⁿ(G, V)` of the discrete module `V`. The copy
`ULift A` of `A` places the trivial representation in the universe of `V`. -/
noncomputable def extTrivialEquivContinuousCohomology :
    Ext.{w} (of (trivial A G (ULift.{max v t} A))) V n ≃ₗ[A]
      continuousCohomology n ((equivSmoothDiscreteTopRep A G).functor.obj V).obj :=
  CochainComplex.extLinearEquivHomologyOfResolution (homogeneousResolutionι.{u, v, max u t} V)
    (homogeneousResolutionι_d.{u, v, max u t} V)
    (homogeneousResolution_exact_zero.{u, v, max u t} V)
    (homogeneousResolution_exactAt_succ.{u, v, max u t} V)
    (subsingleton_ext_trivial_homogeneousResolution.{w, u, v, t} V)
    (TopRep.homogeneousCochains (disc.{u, v, t} V).obj)
    (homogeneousCochainsEquivHom.{u, v, t} V) (homogeneousCochainsEquivHom_comp_d.{u, v, t} V) n

/-- **The isomorphism `Extⁿ(A, V) ≃ Hⁿ(G, V)` on cocycles**: a homogeneous `n`-cocycle `x` of the
discrete module `V` gives a morphism from `A` to the term of degree `n` of the homogeneous
resolution of `V`. Its class in `Extⁿ(A, V)` goes to the class of `x` in `Hⁿ(G, V)`. By
`CochainComplex.extMk_surjective` each element of `Extⁿ(A, V)` is of this form. -/
theorem extTrivialEquivContinuousCohomology_extMk
    (x : (TopRep.homogeneousCochains ((equivSmoothDiscreteTopRep A G).functor.obj V).obj).X n)
    (hx : ((TopRep.homogeneousCochains
      ((equivSmoothDiscreteTopRep A G).functor.obj V).obj).d n (n + 1)).hom x = 0) :
    extTrivialEquivContinuousCohomology.{w, u, v, t} V n
      (((homogeneousResolutionFunctor.{u, v, max u t} A G).obj V).extMk
        (homogeneousResolutionι.{u, v, max u t} V) (homogeneousResolutionι_d.{u, v, max u t} V)
        (homogeneousResolution_exact_zero.{u, v, max u t} V)
        (homogeneousResolution_exactAt_succ.{u, v, max u t} V)
        (homogeneousCochainsEquivHom.{u, v, t} V n x)
        (homogeneousCochainsEquivHom_comp_d_eq_zero.{u, v, t} V n x hx)) =
    TopRep.cochainClass _ n x hx := by
  rw [TopRep.cochainClass_def]
  exact CochainComplex.extLinearEquivHomologyOfResolution_extMk _ _ _ _ _ _ _ _ _ _ _
    (congrArg (homogeneousCochainsEquivHom.{u, v, t} V n)
      (HomologicalComplex.iCycles_cyclesMkOfEq _ x (n + 1) _ hx))

variable {V} {W : SmoothRep.{max u v t} A G}

/-- The isomorphism `Extⁿ(A, V) ≃ Hⁿ(G, V)` is natural in `V`. -/
theorem extTrivialEquivContinuousCohomology_comp_mk₀ (f : V ⟶ W)
    (x : Ext.{w} (of (trivial A G (ULift.{max v t} A))) V n) :
    extTrivialEquivContinuousCohomology.{w, u, v, t} W n (x.comp (Ext.mk₀ f) (add_zero n)) =
      ((continuousCohomologyFunctor A G n).map
        ((equivSmoothDiscreteTopRep A G).functor.map f).hom).hom
          (extTrivialEquivContinuousCohomology.{w, u, v, t} V n x) :=
  -- `continuousCohomologyFunctor` is by definition the homology of `homogeneousCochainsFunctor`
  CochainComplex.extLinearEquivHomologyOfResolution_comp_mk₀
    (homogeneousResolutionι.{u, v, max u t} V)
    (homogeneousResolutionι_d.{u, v, max u t} V)
    (homogeneousResolution_exact_zero.{u, v, max u t} V)
    (homogeneousResolution_exactAt_succ.{u, v, max u t} V)
    (subsingleton_ext_trivial_homogeneousResolution.{w, u, v, t} V)
    (TopRep.homogeneousCochains (disc.{u, v, t} V).obj) (homogeneousCochainsEquivHom.{u, v, t} V)
    (homogeneousCochainsEquivHom_comp_d.{u, v, t} V)
    (homogeneousResolutionι.{u, v, max u t} W) (homogeneousResolutionι_d.{u, v, max u t} W)
    (homogeneousResolution_exact_zero.{u, v, max u t} W)
    (homogeneousResolution_exactAt_succ.{u, v, max u t} W)
    (homogeneousResolutionι_comp_map.{u, v, max u t} f)
    (subsingleton_ext_trivial_homogeneousResolution.{w, u, v, t} W)
    (TopRep.homogeneousCochains (disc.{u, v, t} W).obj)
    (homogeneousCochainsEquivHom.{u, v, t} W)
    (homogeneousCochainsEquivHom_comp_d.{u, v, t} W)
    ((ContinuousCohomology.homogeneousCochainsFunctor A G).map
      ((equivSmoothDiscreteTopRep A G).functor.map f).hom)
    (homogeneousCochainsEquivHom_comp_map.{u, v, t} f) n x

/-- **The isomorphism `Extⁿ(A, V) ≃ Hⁿ(G, V)` in degree zero**: under `H⁰(G, V) ≅ V^G`, the class of
a morphism `f : A ⟶ V` goes to the invariant vector `f 1`. -/
@[simp]
theorem coe_zeroIso_hom_extTrivialEquivContinuousCohomology_mk₀
    (f : of (trivial A G (ULift.{max v t} A)) ⟶ V) :
    ((ContinuousCohomology.zeroIso ((equivSmoothDiscreteTopRep A G).functor.obj V).obj).hom
      (extTrivialEquivContinuousCohomology.{w, u, v, t} V 0 (Ext.mk₀ f))).val =
        f.hom.hom (⟨1⟩ : ULift.{max v t} A) := by
  let v := (invariantsEquivTrivialHom.{u, v, max v t} V).symm f
  -- the constant cocycle of the invariant vector `v = f 1`
  let z := TauCeti.ContinuousCohomology.degreeZeroCocycle (disc.{u, v, t} V).obj v.val v.property
  have hz : homogeneousCochainsEquivHom.{u, v, t} V 0
      ((TopRep.homogeneousCochains (disc.{u, v, t} V).obj).iCycles 0 z) =
        f ≫ homogeneousResolutionι.{u, v, max u t} V := by
    rw [homogeneousCochainsEquivHom_iCycles_degreeZeroCocycle.{u, v, t} V v,
      LinearEquiv.apply_symm_apply]
  have hf : (f ≫ homogeneousResolutionι.{u, v, max u t} V) ≫
      ((homogeneousResolutionFunctor.{u, v, max u t} A G).obj V).d 0 (0 + 1) = 0 := by
    rw [Category.assoc, homogeneousResolutionι_d, comp_zero]
  have hE : extTrivialEquivContinuousCohomology.{w, u, v, t} V 0 (Ext.mk₀ f) = _ :=
    (congrArg _ (CochainComplex.extMk_comp_ι ..).symm).trans
      (CochainComplex.extLinearEquivHomologyOfResolution_extMk _ _ _ _ _ _ _ _ _ hf z hz)
  rw [hE]
  refine (congrArg (fun y ↦ ((ContinuousCohomology.zeroIso (disc.{u, v, t} V).obj).hom y).val)
    (TauCeti.ContinuousCohomology.π_degreeZeroCocycle (X := (disc.{u, v, t} V).obj)
      v.val v.property)).trans ?_
  exact (TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass (X := (disc.{u, v, t} V).obj)
    v.val v.property).trans
    (coe_invariantsEquivTrivialHom_symm_apply.{u, v, max v t} V f)

end Resolution

section OpenSubgroup

variable {A : Type u} [CommRing A] [TopologicalSpace A] [DiscreteTopology A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : OpenSubgroup G) [CompactSpace U]
  [HasExt.{w} (SmoothRep.{max u v} A G)] (V : SmoothRep.{max u v} A G) (n : ℕ)

/-- **Derived invariants are continuous cohomology.** For a compact open subgroup `U` of a
topological group `G` and a smooth representation `V` of `G` over `A`, the group
`Extⁿ(A[G ⧸ U], V)` in smooth representations of `G` is the continuous cohomology `Hⁿ(U, V)` of `U`
with coefficients in the discrete module `V`. -/
noncomputable def _root_.OpenSubgroup.extOfMulActionQuotientEquivContinuousCohomology :
    Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n ≃ₗ[A]
      continuousCohomology n ((equivSmoothDiscreteTopRep A (U : Subgroup G)).functor.obj
        ((resFunctor.{max u v} A (⟨(U : Subgroup G).subtype, continuous_subtypeVal⟩ :
          (U : Subgroup G) →ₜ* G)).obj V)).obj :=
  letI := HasExt.standard (SmoothRep.{max u v} A (U : Subgroup G))
  haveI : CompactSpace (U : Subgroup G) := ‹CompactSpace U›
  (U.extOfMulActionQuotientEquiv V n).trans (extTrivialEquivContinuousCohomology.{_, u, v, 0} _ n)

/-- The isomorphism `Extⁿ(A[G ⧸ U], V) ≃ Hⁿ(U, V)` is Frobenius reciprocity on `Ext`, followed by
the isomorphism `Extⁿ(A, V) ≃ Hⁿ(U, V)` for the compact group `U`. -/
theorem _root_.OpenSubgroup.extOfMulActionQuotientEquivContinuousCohomology_apply
    (x : Ext.{w} (of (ofMulAction A G (G ⧸
    (U : Subgroup G)))) V n) :
    letI := HasExt.standard (SmoothRep.{max u v} A (U : Subgroup G))
    haveI : CompactSpace (U : Subgroup G) := ‹CompactSpace U›
    OpenSubgroup.extOfMulActionQuotientEquivContinuousCohomology U V n x =
      extTrivialEquivContinuousCohomology.{_, u, v, 0} _ n (U.extOfMulActionQuotientEquiv V n x) :=
  (rfl)

/-- The isomorphism `Extⁿ(A[G ⧸ U], V) ≃ Hⁿ(U, V)` is natural in `V`. -/
theorem _root_.OpenSubgroup.extOfMulActionQuotientEquivContinuousCohomology_comp_mk₀
    {V W : SmoothRep.{max u v} A G}
    (f : V ⟶ W) (x : Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n) :
    OpenSubgroup.extOfMulActionQuotientEquivContinuousCohomology U W n
      (x.comp (Ext.mk₀ f) (add_zero n)) =
      ((continuousCohomologyFunctor A (U : Subgroup G) n).map
        ((equivSmoothDiscreteTopRep A (U : Subgroup G)).functor.map
          ((resFunctor.{max u v} A (⟨(U : Subgroup G).subtype, continuous_subtypeVal⟩ :
            (U : Subgroup G) →ₜ* G)).map f)).hom).hom
          (OpenSubgroup.extOfMulActionQuotientEquivContinuousCohomology U V n x) := by
  let := HasExt.standard (SmoothRep.{max u v} A (U : Subgroup G))
  have : CompactSpace (U : Subgroup G) := ‹CompactSpace U›
  rw [OpenSubgroup.extOfMulActionQuotientEquivContinuousCohomology_apply]
  exact (congrArg (extTrivialEquivContinuousCohomology.{_, u, v, 0} _ n)
    (U.extOfMulActionQuotientEquiv_comp_mk₀ V n f x)).trans
      (extTrivialEquivContinuousCohomology_comp_mk₀.{_, u, v, 0} n _ _)

variable {V} in
/-- **The isomorphism `Extⁿ(A[G ⧸ U], V) ≃ Hⁿ(U, V)` in degree zero**: under `H⁰(U, V) ≅ V^U`, the
class of a morphism `f : A[G ⧸ U] ⟶ V` goes to the value of `f` at the coset `U`. -/
@[simp]
theorem _root_.OpenSubgroup.coe_zeroIso_hom_extOfMulActionQuotientEquivContinuousCohomology_mk₀
    (f : of (ofMulAction A G (G ⧸ (U : Subgroup G))) ⟶ V) :
    ((ContinuousCohomology.zeroIso ((equivSmoothDiscreteTopRep A (U : Subgroup G)).functor.obj
      ((resFunctor.{max u v} A (⟨(U : Subgroup G).subtype, continuous_subtypeVal⟩ :
        (U : Subgroup G) →ₜ* G)).obj V)).obj).hom
          (U.extOfMulActionQuotientEquivContinuousCohomology.{w} V 0 (Ext.mk₀ f))).val =
      f.hom.hom (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1) := by
  let := HasExt.standard (SmoothRep.{max u v} A (U : Subgroup G))
  have : CompactSpace (U : Subgroup G) := ‹CompactSpace U›
  rw [OpenSubgroup.extOfMulActionQuotientEquivContinuousCohomology_apply]
  refine (congrArg (fun y ↦ ((ContinuousCohomology.zeroIso _).hom
    (extTrivialEquivContinuousCohomology.{_, u, v, 0} _ 0 y)).val)
      (U.extOfMulActionQuotientEquiv_mk₀ V f)).trans ?_
  refine (coe_zeroIso_hom_extTrivialEquivContinuousCohomology_mk₀.{_, u, v, 0} _).trans ?_
  -- the composite sends `1` to `f` of the image of the identity-coset vector of `c-Ind_U^G A`
  exact congrArg f.hom.hom ((congrArg (cIndTrivialIso A U).hom.hom.hom
    (cIndUnit_hom_hom_apply U.isOpen (of (trivial A (U : Subgroup G) (ULift.{v} A))) ⟨1⟩)).trans
      (cIndTrivialIso_hom_compactInductionUnit A U ⟨1⟩))

end OpenSubgroup

end TauCeti.SmoothRep
