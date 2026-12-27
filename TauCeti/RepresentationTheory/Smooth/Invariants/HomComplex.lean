/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom
public import TauCeti.Algebra.Homology.LinearHomComplex.Single
public import TauCeti.RepresentationTheory.Smooth.Projective

/-!
# Unbounded derived invariants and the Hom complex out of `A[G ⧸ U]`

Let `U` be an open subgroup of a topological group `G`. The Hom complex from `A[G ⧸ U]`, placed in
degree zero, to a cochain complex `X` of smooth representations is the complex `X^U` of
`U`-invariants. If `U` is compact of invertible pro-order in `A`, then `A[G ⧸ U]` is projective, so
this complex computes the derived Hom out of `A[G ⧸ U]` for every unbounded `X`, without a
resolution of `X`.

## Main definitions

* `TauCeti.SmoothRep.linearHomComplexOfMulActionQuotientIso`: the natural isomorphism
  `Hom^•(A[G ⧸ U][0], X) ≅ X^U`.
* `TauCeti.SmoothRep.derivedHomOfMulActionQuotientIso`: `RHom(A[G ⧸ U], X) ≅ X^U` in `D(A)`, for
  `U` compact open of invertible pro-order in `A`.

## References

* C. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §2.5, Proposition
  (Frobenius reciprocity).
* [Stacks Project, Tag 0A5W](https://stacks.math.columbia.edu/tag/0A5W), for the Hom complex.
-/

public section

open CategoryTheory DerivedCategory Opposite Representation

universe t t' u v

namespace TauCeti.SmoothRep

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] (U : OpenSubgroup G)

/-- **The Hom complex out of `A[G ⧸ U]` is the complex of `U`-invariants**, naturally in the
cochain complex of smooth representations. -/
noncomputable def linearHomComplexOfMulActionQuotientIso :
    (linearHomComplexFunctor A).obj (op ((CochainComplex.singleFunctor _ 0).obj
      (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G)))))) ≅
      (invariantsFunctor A (U : Subgroup G)).mapHomologicalComplex (ComplexShape.up ℤ) :=
  CochainComplex.linearHomComplexSingleSourceIso A _ ≪≫
    NatIso.mapHomologicalComplex (linearCoyonedaObjIsoInvariantsFunctor A U) _

variable [CompactSpace U]
  [HasKInjectiveResolutions (SmoothRep.{max u v} A G)]
  [HasDerivedCategory.{t} (SmoothRep.{max u v} A G)]
  [HasDerivedCategory.{t'} (ModuleCat.{max u v} A)]

/-- **Derived invariants of an unbounded complex.** For a compact open subgroup `U` of invertible
pro-order in `A`, the derived Hom complex `RHom(A[G ⧸ U], X)` of a cochain complex `X` of smooth
representations is the complex `X^U` of `U`-invariants. -/
noncomputable def derivedHomOfMulActionQuotientIso
    (hU : HasUnitProOrder A U) (X : CochainComplex (SmoothRep.{max u v} A G) ℤ) :
    ((derivedHom A (SmoothRep.{max u v} A G)).obj (op (Q.obj ((CochainComplex.singleFunctor _ 0).obj
      (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G)))))))).obj (Q.obj X) ≅
      Q.obj (((invariantsFunctor A (U : Subgroup G)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        X) :=
  have := projective_ofMulAction_quotient U hU
  have := CochainComplex.isKProjective_of_projective ((CochainComplex.singleFunctor _ 0).obj
    (SmoothRep.of (ofMulAction A G (G ⧸ (U : Subgroup G))))) 0
  derivedHomQObjIsoOfIsKProjective A _ X ≪≫
    Q.mapIso ((linearHomComplexOfMulActionQuotientIso A U).app X)

end TauCeti.SmoothRep
