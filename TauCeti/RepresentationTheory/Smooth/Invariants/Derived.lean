/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree
public import TauCeti.Algebra.Homology.Ext.AcyclicResolution
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Ext
public import TauCeti.RepresentationTheory.Smooth.HomogeneousResolution
public import TauCeti.RepresentationTheory.Smooth.Invariants.Representable
import TauCeti.Algebra.Homology.Ext.TopModuleResolution
import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
import TauCeti.RepresentationTheory.Smooth.Induction.DiscreteComparison
import TauCeti.RepresentationTheory.Smooth.Projective
import TauCeti.RepresentationTheory.Smooth.Res.Exact

/-!
# Derived invariants of smooth representations are continuous cohomology

Let `U` be a compact open subgroup of `G` and `V` a smooth representation of `G` over a commutative
ring `A`. This file identifies the derived `U`-invariants `Extⁿ(A[G ⧸ U], V)`, computed in the
category of smooth representations of `G`, with the continuous cohomology `Hⁿ(U, V)` of `U` with
coefficients in the discrete module `V`. The identification is `A`-linear and natural in `V`.

## Main definitions

* `TauCeti.SmoothRep.extTrivialEquivContinuousCohomology`: for a compact group `G`, the
  isomorphism `Extⁿ(A, V) ≃ₗ[A] Hⁿ(G, V)`.
* `TauCeti.SmoothRep.extOfMulActionQuotientEquivContinuousCohomology`: for a compact open subgroup
  `U` of `G`, the isomorphism `Extⁿ(A[G ⧸ U], V) ≃ₗ[A] Hⁿ(U, V)`.
* `TauCeti.SmoothRep.homogeneousCochainsEquivHom`: the homogeneous cochains of `V` as morphisms from
  the trivial representation to the homogeneous resolution of `V`.

## Main results

* `TauCeti.SmoothRep.homogeneousCochainsEquivHom_comp_d` and
  `TauCeti.SmoothRep.homogeneousCochainsEquivHom_comp_map`: the description of the homogeneous
  cochains by morphisms commutes with the differentials and is natural in `V`.
* `TauCeti.SmoothRep.extTrivialEquivContinuousCohomology_extMk`: the first isomorphism sends the
  class of a homogeneous cocycle, seen as a morphism into the homogeneous resolution, to its class
  in continuous cohomology.
* `TauCeti.SmoothRep.extOfMulActionQuotientEquivContinuousCohomology_apply`: the second isomorphism
  is Frobenius reciprocity on `Ext`, followed by the first isomorphism for `U`.
* `TauCeti.SmoothRep.extTrivialEquivContinuousCohomology_comp_mk₀` and
  `TauCeti.SmoothRep.extOfMulActionQuotientEquivContinuousCohomology_comp_mk₀`: the two
  isomorphisms are natural in `V`.
* `TauCeti.SmoothRep.coe_zeroIso_hom_extTrivialEquivContinuousCohomology_mk₀` and
  `TauCeti.SmoothRep.coe_zeroIso_hom_extOfMulActionQuotientEquivContinuousCohomology_mk₀`: in degree
  zero, where `H⁰` is the module of invariant vectors, the two isomorphisms send a morphism to its
  value at `1 : A` and at the coset `U`.

## Implementation notes

The homogeneous resolution of `V`, whose terms are iterated spaces `C(G, W)` of continuous maps,
is a resolution by smooth representations. A term `C(G, W)` is smoothly induced from the trivial
subgroup, so it is acyclic for the trivial representation. The invariants of the resolution are
Mathlib's homogeneous cochains.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §2
  (the standard resolution) and (1.3.7) (acyclicity of induced modules).
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Representation

universe w w' u v

namespace TauCeti.SmoothRep

section Acyclic

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

private theorem subsingleton_ext_trivial_indFunctor_bot [HasExt.{w} (SmoothRep.{max u v} A G)]
    (Y : SmoothRep.{max u v} A (⊥ : Subgroup G)) (n : ℕ) :
    Subsingleton (Ext.{w} (of (trivial A G (ULift.{v} A)))
      ((indFunctor.{u, v, u} A (⊥ : Subgroup G)).obj Y) (n + 1)) := by
  let := HasExt.standard (SmoothRep.{max u v} A (⊥ : Subgroup G))
  have hP : Projective ((resFunctor.{max u v} A
      (⟨(⊥ : Subgroup G).subtype, continuous_subtypeVal⟩ : (⊥ : Subgroup G) →ₜ* G)).obj
        (of (trivial A G (ULift.{v} A)))) :=
    projective_trivial (A := A) (G := (⊥ : Subgroup G)) hasUnitProOrder_of_subsingleton
  have := Functor.preservesFiniteColimits_of_preservesHomology
    (indFunctor.{u, v, u} A (⊥ : Subgroup G))
  have hS : Subsingleton (Ext ((resFunctor.{max u v} A
      (⟨(⊥ : Subgroup G).subtype, continuous_subtypeVal⟩ : (⊥ : Subgroup G) →ₜ* G)).obj
        (of (trivial A G (ULift.{v} A)))) Y (n + 1)) :=
    Ext.subsingleton_of_projective _ Y n
  exact (resIndAdjunction.{u, v, u} A (⊥ : Subgroup G)).extEquiv.symm.toEquiv.subsingleton

variable [TopologicalSpace A] [DiscreteTopology A] [CompactSpace G]

/-- The smooth representation underlying a smooth discrete topological representation. An
abbreviation, so that the instances and lemmas of the equivalence apply to it. -/
private abbrev under (X : SmoothDiscreteTopRep.{u, v, max u v} A G) : SmoothRep.{max u v} A G :=
  (equivSmoothDiscreteTopRep A G).inverse.obj X

private theorem subsingleton_ext_trivial_coind₁ [HasExt.{w} (SmoothRep.{max u v} A G)]
    (X : SmoothDiscreteTopRep.{u, v, max u v} A G) (n : ℕ) :
    Subsingleton (Ext.{w} (of (trivial A G (ULift.{v} A)))
      (under ⟨X.obj.coind₁, X.property.coind₁⟩) (n + 1)) := by
  have := subsingleton_ext_trivial_indFunctor_bot.{w} ((resFunctor.{max u v} A
    (⟨(⊥ : Subgroup G).subtype, continuous_subtypeVal⟩ : (⊥ : Subgroup G) →ₜ* G)).obj (under X)) n
  exact (extAddEquivOfIso (Iso.refl _)
    (coind₁IsoIndFunctorBot.{u, v, u} X) (n + 1)).toEquiv.subsingleton

end Acyclic

section Resolution

variable {A : Type u} [CommRing A] [TopologicalSpace A] [DiscreteTopology A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- `V` with the discrete topology. An abbreviation, so that the instances and lemmas of the
equivalence apply to it. -/
private abbrev disc (V : SmoothRep.{max u v} A G) : SmoothDiscreteTopRep.{u, v, max u v} A G :=
  (equivSmoothDiscreteTopRep A G).functor.obj V

/-- The homogeneous cochains of degree `n` are the invariants of the term of degree `n` of
`homogeneousResolution V`. The equivalence is the identity: `TopRep.homogeneousCochains` applies the
invariants functor to each term `TopRep.resolutionX (disc V).obj (n + 1)`, and by
`homogeneousResolution_X` this term has the elements and the action of the term of
`homogeneousResolution V`. All later steps go between the two complexes by this equivalence. -/
private noncomputable def cochainsEquivInvariants (V : SmoothRep.{max u v} A G) (n : ℕ) :
    (TopRep.homogeneousCochains (disc V).obj).X n ≃ₗ[A]
      ((homogeneousResolution.{u, v, u} V).X n).obj.ρ.invariants :=
  LinearEquiv.refl A ((homogeneousResolution.{u, v, u} V).X n).obj.ρ.invariants

/-- **Homogeneous cochains are morphisms into the homogeneous resolution.** The homogeneous
`n`-cochains of the discrete module `V` are the invariants of the term of degree `n` of
`homogeneousResolution V`, that is, the morphisms from the trivial representation on `A` to it. -/
noncomputable def homogeneousCochainsEquivHom (V : SmoothRep.{max u v} A G) (n : ℕ) :
    (TopRep.homogeneousCochains ((equivSmoothDiscreteTopRep A G).functor.obj V).obj).X n ≃ₗ[A]
      (of (trivial A G (ULift.{v} A)) ⟶ (homogeneousResolution.{u, v, u} V).X n) :=
  (cochainsEquivInvariants V n).trans
    (invariantsEquivTrivialHom ((homogeneousResolution.{u, v, u} V).X n))

/-- The morphism of a homogeneous cochain `x` sends `a` to `a • x`. -/
theorem homogeneousCochainsEquivHom_hom_hom_apply (V : SmoothRep.{max u v} A G) (n : ℕ)
    (x : (TopRep.homogeneousCochains ((equivSmoothDiscreteTopRep A G).functor.obj V).obj).X n)
    (a : ULift.{v} A) :
    (homogeneousCochainsEquivHom V n x).hom.hom a =
      a.down • (x.val : (TopRep.resolutionX
        ((equivSmoothDiscreteTopRep A G).functor.obj V).obj (n + 1)).V) :=
  invariantsEquivTrivialHom_hom_hom_apply _ (cochainsEquivInvariants V n x) a

/-- The homogeneous cochain of a morphism `f` from the trivial representation is `f 1`. -/
theorem coe_homogeneousCochainsEquivHom_symm_apply (V : SmoothRep.{max u v} A G) (n : ℕ)
    (f : of (trivial A G (ULift.{v} A)) ⟶ (homogeneousResolution.{u, v, u} V).X n) :
    ((homogeneousCochainsEquivHom V n).symm f).val = f.hom.hom (⟨1⟩ : ULift.{v} A) :=
  -- `cochainsEquivInvariants` is the identity
  coe_invariantsEquivTrivialHom_symm_apply _ f

/-- The equivalence `homogeneousCochainsEquivHom` commutes with the differentials. -/
theorem homogeneousCochainsEquivHom_comp_d (V : SmoothRep.{max u v} A G) (n : ℕ)
    (x : (TopRep.homogeneousCochains ((equivSmoothDiscreteTopRep A G).functor.obj V).obj).X n) :
    homogeneousCochainsEquivHom V n x ≫ (homogeneousResolution.{u, v, u} V).d n (n + 1) =
      homogeneousCochainsEquivHom V (n + 1) (((TopRep.homogeneousCochains
        ((equivSmoothDiscreteTopRep A G).functor.obj V).obj).d n (n + 1)).hom x) :=
  invariantsEquivTrivialHom_comp _ _ _ ((homogeneousResolution_d_apply V n _).trans
    (TopRep.homogeneousCochains.d_apply (disc V).obj n x).symm)

/-- The morphism of a homogeneous cocycle is a cocycle of the homogeneous resolution. -/
theorem homogeneousCochainsEquivHom_comp_d_eq_zero (V : SmoothRep.{max u v} A G) (n : ℕ)
    (x : (TopRep.homogeneousCochains ((equivSmoothDiscreteTopRep A G).functor.obj V).obj).X n)
    (hx : ((TopRep.homogeneousCochains
      ((equivSmoothDiscreteTopRep A G).functor.obj V).obj).d n (n + 1)).hom x = 0) :
    homogeneousCochainsEquivHom V n x ≫ (homogeneousResolution.{u, v, u} V).d n (n + 1) = 0 := by
  rw [homogeneousCochainsEquivHom_comp_d, hx, map_zero]

/-- The equivalence `homogeneousCochainsEquivHom` is natural in `V`: composition with
`homogeneousResolutionMap f` corresponds to the map of homogeneous cochains induced by `f`. -/
theorem homogeneousCochainsEquivHom_comp_map {V W : SmoothRep.{max u v} A G} (f : V ⟶ W) (n : ℕ)
    (x : (TopRep.homogeneousCochains ((equivSmoothDiscreteTopRep A G).functor.obj V).obj).X n) :
    homogeneousCochainsEquivHom V n x ≫ (homogeneousResolutionMap.{u, v, u} f).f n =
      homogeneousCochainsEquivHom W n ((((ContinuousCohomology.homogeneousCochainsFunctor A G).map
        ((equivSmoothDiscreteTopRep A G).functor.map f).hom).f n).hom x) :=
  -- a map of homogeneous cochains is the restriction of `resolutionMap` to the invariants, by the
  -- definition of `ContinuousCohomology.homogeneousCochainsFunctor`
  invariantsEquivTrivialHom_comp _ _ _ (homogeneousResolutionMap_f_apply f n x.val)

variable [HasExt.{w} (SmoothRep.{max u v} A G)] (V : SmoothRep.{max u v} A G) (n : ℕ)

/-- The terms of the resolution are acyclic for the trivial representation. -/
private theorem subsingleton_ext_homogeneousResolution (j k : ℕ) :
    Subsingleton (Ext.{w} (of (trivial A G (ULift.{v} A)))
      ((homogeneousResolution.{u, v, u} V).X j) (k + 1)) :=
  -- by `homogeneousResolution_X`, the term in degree `j` is `C(G, -)` of `resolutionX V j`
  subsingleton_ext_trivial_coind₁.{w}
    ⟨TopRep.resolutionX (disc V).obj j, (disc V).property.resolutionX j⟩ k

/-- **Continuous cohomology is `Ext` from the trivial representation.** For a compact
topological group `G` and a smooth representation `V` of `G` over `A`, the group `Extⁿ(A, V)` in
smooth representations is the continuous cohomology `Hⁿ(G, V)` of the discrete module `V`. The copy
`ULift A` of `A` places the trivial representation in the universe of `V`. -/
noncomputable def extTrivialEquivContinuousCohomology :
    Ext.{w} (of (trivial A G (ULift.{v} A))) V n ≃ₗ[A]
      continuousCohomology n ((equivSmoothDiscreteTopRep A G).functor.obj V).obj :=
  CochainComplex.extLinearEquivHomologyOfResolution (homogeneousResolutionι.{u, v, u} V)
    (homogeneousResolutionι_d V) (homogeneousResolution_exact_zero V)
    (homogeneousResolution_exactAt_succ V) (subsingleton_ext_homogeneousResolution V)
    (TopRep.homogeneousCochains (disc V).obj)
    (homogeneousCochainsEquivHom V) (homogeneousCochainsEquivHom_comp_d V) n

/-- **The isomorphism `Extⁿ(A, V) ≃ Hⁿ(G, V)` on cocycles**: a homogeneous `n`-cocycle `x` of the
discrete module `V` gives a morphism from `A` to the term of degree `n` of the homogeneous
resolution of `V`. Its class in `Extⁿ(A, V)` goes to the class of `x` in `Hⁿ(G, V)`. By
`CochainComplex.extMk_surjective` each element of `Extⁿ(A, V)` is of this form. -/
theorem extTrivialEquivContinuousCohomology_extMk
    (x : (TopRep.homogeneousCochains ((equivSmoothDiscreteTopRep A G).functor.obj V).obj).X n)
    (hx : ((TopRep.homogeneousCochains
      ((equivSmoothDiscreteTopRep A G).functor.obj V).obj).d n (n + 1)).hom x = 0) :
    extTrivialEquivContinuousCohomology.{w} V n ((homogeneousResolution.{u, v, u} V).extMk
      (homogeneousResolutionι V) (homogeneousResolutionι_d V) (homogeneousResolution_exact_zero V)
      (homogeneousResolution_exactAt_succ V) (homogeneousCochainsEquivHom V n x)
      (homogeneousCochainsEquivHom_comp_d_eq_zero V n x hx)) =
    TopRep.cochainClass _ n x hx := by
  rw [TopRep.cochainClass_def]
  exact CochainComplex.extLinearEquivHomologyOfResolution_extMk _ _ _ _ _ _ _ _ _ _ _
    (congrArg (homogeneousCochainsEquivHom V n)
      (HomologicalComplex.iCycles_cyclesMkOfEq _ x (n + 1) _ hx))

variable {V} {W : SmoothRep.{max u v} A G}

/-- The isomorphism `Extⁿ(A, V) ≃ Hⁿ(G, V)` is natural in `V`. -/
theorem extTrivialEquivContinuousCohomology_comp_mk₀ (f : V ⟶ W)
    (x : Ext.{w} (of (trivial A G (ULift.{v} A))) V n) :
    extTrivialEquivContinuousCohomology W n (x.comp (Ext.mk₀ f) (add_zero n)) =
      ((continuousCohomologyFunctor A G n).map
        ((equivSmoothDiscreteTopRep A G).functor.map f).hom).hom
          (extTrivialEquivContinuousCohomology V n x) :=
  -- `continuousCohomologyFunctor` is by definition the homology of `homogeneousCochainsFunctor`
  CochainComplex.extLinearEquivHomologyOfResolution_comp_mk₀ (homogeneousResolutionι.{u, v, u} V)
    (homogeneousResolutionι_d V)
    (homogeneousResolution_exact_zero V) (homogeneousResolution_exactAt_succ V)
    (subsingleton_ext_homogeneousResolution V)
    (TopRep.homogeneousCochains (disc V).obj) (homogeneousCochainsEquivHom V)
    (homogeneousCochainsEquivHom_comp_d V)
    (homogeneousResolutionι.{u, v, u} W) (homogeneousResolutionι_d W)
    (homogeneousResolution_exact_zero W) (homogeneousResolution_exactAt_succ W)
    (homogeneousResolutionι_comp_map f)
    (subsingleton_ext_homogeneousResolution W) (TopRep.homogeneousCochains (disc W).obj)
    (homogeneousCochainsEquivHom W)
    (homogeneousCochainsEquivHom_comp_d W)
    ((ContinuousCohomology.homogeneousCochainsFunctor A G).map
      ((equivSmoothDiscreteTopRep A G).functor.map f).hom)
    (homogeneousCochainsEquivHom_comp_map f) n x

/-- **The isomorphism `Extⁿ(A, V) ≃ Hⁿ(G, V)` in degree zero**: under `H⁰(G, V) ≅ V^G`, the class of
a morphism `f : A ⟶ V` goes to the invariant vector `f 1`. -/
@[simp]
theorem coe_zeroIso_hom_extTrivialEquivContinuousCohomology_mk₀
    (f : of (trivial A G (ULift.{v} A)) ⟶ V) :
    ((ContinuousCohomology.zeroIso ((equivSmoothDiscreteTopRep A G).functor.obj V).obj).hom
      (extTrivialEquivContinuousCohomology.{w} V 0 (Ext.mk₀ f))).val =
        f.hom.hom (⟨1⟩ : ULift.{v} A) := by
  let v := (invariantsEquivTrivialHom V).symm f
  -- the constant cocycle of the invariant vector `v = f 1`
  let z := TauCeti.ContinuousCohomology.degreeZeroCocycle (disc V).obj v.val v.property
  have hz : homogeneousCochainsEquivHom V 0
      ((TopRep.homogeneousCochains (disc V).obj).iCycles 0 z) =
        f ≫ homogeneousResolutionι.{u, v, u} V := by
    have h := invariantsEquivTrivialHom_comp v (homogeneousResolutionι.{u, v, u} V)
      (cochainsEquivInvariants V 0 ((TopRep.homogeneousCochains (disc V).obj).iCycles 0 z))
      ((homogeneousResolutionι_apply V v.val).trans
        (TauCeti.ContinuousCohomology.coe_iCycles_degreeZeroCocycle (X := (disc V).obj)
          v.val v.property).symm)
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hf : (f ≫ homogeneousResolutionι.{u, v, u} V) ≫
      (homogeneousResolution.{u, v, u} V).d 0 (0 + 1) = 0 := by
    rw [Category.assoc, homogeneousResolutionι_d, comp_zero]
  have hE : extTrivialEquivContinuousCohomology.{w} V 0 (Ext.mk₀ f) = _ :=
    (congrArg _ (CochainComplex.extMk_comp_ι ..).symm).trans
      (CochainComplex.extLinearEquivHomologyOfResolution_extMk _ _ _ _ _ _ _ _ _ hf z hz)
  rw [hE]
  refine (congrArg (fun y ↦ ((ContinuousCohomology.zeroIso (disc V).obj).hom y).val)
    (TauCeti.ContinuousCohomology.π_degreeZeroCocycle (X := (disc V).obj)
      v.val v.property)).trans ?_
  exact (TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass (X := (disc V).obj)
    v.val v.property).trans
    (coe_invariantsEquivTrivialHom_symm_apply V f)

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
noncomputable def extOfMulActionQuotientEquivContinuousCohomology :
    Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n ≃ₗ[A]
      continuousCohomology n ((equivSmoothDiscreteTopRep A (U : Subgroup G)).functor.obj
        ((resFunctor.{max u v} A (⟨(U : Subgroup G).subtype, continuous_subtypeVal⟩ :
          (U : Subgroup G) →ₜ* G)).obj V)).obj :=
  letI := HasExt.standard (SmoothRep.{max u v} A (U : Subgroup G))
  haveI : CompactSpace (U : Subgroup G) := ‹CompactSpace U›
  (extOfMulActionQuotientEquiv U V n).trans (extTrivialEquivContinuousCohomology _ n)

/-- The isomorphism `Extⁿ(A[G ⧸ U], V) ≃ Hⁿ(U, V)` is Frobenius reciprocity on `Ext`, followed by
the isomorphism `Extⁿ(A, V) ≃ Hⁿ(U, V)` for the compact group `U`. -/
theorem extOfMulActionQuotientEquivContinuousCohomology_apply
    (x : Ext.{w} (of (ofMulAction A G (G ⧸
    (U : Subgroup G)))) V n) :
    letI := HasExt.standard (SmoothRep.{max u v} A (U : Subgroup G))
    haveI : CompactSpace (U : Subgroup G) := ‹CompactSpace U›
    extOfMulActionQuotientEquivContinuousCohomology U V n x =
      extTrivialEquivContinuousCohomology _ n (extOfMulActionQuotientEquiv U V n x) :=
  (rfl)

/-- The isomorphism `Extⁿ(A[G ⧸ U], V) ≃ Hⁿ(U, V)` is natural in `V`. -/
theorem extOfMulActionQuotientEquivContinuousCohomology_comp_mk₀ {V W : SmoothRep.{max u v} A G}
    (f : V ⟶ W) (x : Ext.{w} (of (ofMulAction A G (G ⧸ (U : Subgroup G)))) V n) :
    extOfMulActionQuotientEquivContinuousCohomology U W n (x.comp (Ext.mk₀ f) (add_zero n)) =
      ((continuousCohomologyFunctor A (U : Subgroup G) n).map
        ((equivSmoothDiscreteTopRep A (U : Subgroup G)).functor.map
          ((resFunctor.{max u v} A (⟨(U : Subgroup G).subtype, continuous_subtypeVal⟩ :
            (U : Subgroup G) →ₜ* G)).map f)).hom).hom
          (extOfMulActionQuotientEquivContinuousCohomology U V n x) := by
  let := HasExt.standard (SmoothRep.{max u v} A (U : Subgroup G))
  have : CompactSpace (U : Subgroup G) := ‹CompactSpace U›
  exact (congrArg (extTrivialEquivContinuousCohomology _ n)
    (extOfMulActionQuotientEquiv_comp_mk₀ U V n f x)).trans
      (extTrivialEquivContinuousCohomology_comp_mk₀ n _ _)

variable {V} in
/-- **The isomorphism `Extⁿ(A[G ⧸ U], V) ≃ Hⁿ(U, V)` in degree zero**: under `H⁰(U, V) ≅ V^U`, the
class of a morphism `f : A[G ⧸ U] ⟶ V` goes to the value of `f` at the coset `U`. -/
@[simp]
theorem coe_zeroIso_hom_extOfMulActionQuotientEquivContinuousCohomology_mk₀
    (f : of (ofMulAction A G (G ⧸ (U : Subgroup G))) ⟶ V) :
    ((ContinuousCohomology.zeroIso ((equivSmoothDiscreteTopRep A (U : Subgroup G)).functor.obj
      ((resFunctor.{max u v} A (⟨(U : Subgroup G).subtype, continuous_subtypeVal⟩ :
        (U : Subgroup G) →ₜ* G)).obj V)).obj).hom
          (extOfMulActionQuotientEquivContinuousCohomology.{w} U V 0 (Ext.mk₀ f))).val =
      f.hom.hom (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1) := by
  let := HasExt.standard (SmoothRep.{max u v} A (U : Subgroup G))
  have : CompactSpace (U : Subgroup G) := ‹CompactSpace U›
  refine (congrArg (fun y ↦ ((ContinuousCohomology.zeroIso _).hom
    (extTrivialEquivContinuousCohomology _ 0 y)).val)
      (extOfMulActionQuotientEquiv_mk₀ U V f)).trans ?_
  refine (coe_zeroIso_hom_extTrivialEquivContinuousCohomology_mk₀ _).trans ?_
  -- the composite sends `1` to `f` of the image of the identity-coset vector of `c-Ind_U^G A`
  exact congrArg f.hom.hom ((congrArg (cIndTrivialIso A U).hom.hom.hom
    (cIndUnit_hom_hom_apply U.isOpen (of (trivial A (U : Subgroup G) (ULift.{v} A))) ⟨1⟩)).trans
      (cIndTrivialIso_hom_compactInductionUnit A U ⟨1⟩))

end OpenSubgroup

end TauCeti.SmoothRep
