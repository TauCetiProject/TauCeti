/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.FrobeniusLift
public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Basic
public import TauCeti.RingTheory.Ideal.Maps

/-!
# The completed Frobenius on étale algebras over `Λ`-rings

Let `p` be a prime. For a pair `(A, R)` of a perfectly covered `Λ`-ring and an étale algebra
(`TauCeti.EtaleLambdaPair`), the `p`-adic completion `R̂` has a unique Frobenius lift extending the
Adams operation `ψ_p` of `A`, the completed étale Frobenius
(`TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobenius`).

The completion is functorial in the pair, and the completed Frobenius is a natural endomorphism of
this functor. So the ring homomorphism `R → R'` in a morphism of pairs commutes with the Frobenius
maps after completion, although a morphism of pairs contains no condition on them.

## Main definitions

* `TauCeti.EtaleLambdaPair.completion p`: the functor `(A, R) ↦ R̂`.
* `TauCeti.EtaleLambdaPair.toCompletion p`: the natural map `R → R̂`.
* `TauCeti.EtaleLambdaPair.completedFrobenius p`: the Frobenius of `R̂`, as a natural
  transformation.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §2.7, pp. 15–16.
-/

public section

noncomputable section

open CategoryTheory Ideal

universe u v

namespace TauCeti.EtaleLambdaPair

open DeltaRing

variable (p : ℕ)

/-- The functor sending a pair `(A, R)` to the `p`-adic completion of `R`. -/
@[expose, simps obj]
def completion : EtaleLambdaPair.{u, v} ⥤ CommRingCat.{v} where
  obj P := CommRingCat.of (AdicCompletion (span {(p : P.alg)}) P.alg)
  map φ := CommRingCat.ofHom
    (AdicCompletion.mapₐ φ.alg.toIntAlgHom (span_natCast_le_comap (n := p))).toRingHom
  map_id P := CommRingCat.hom_ext <| RingHom.ext fun x ↦
    congr($(AdicCompletion.mapₐ_id (R := ℤ) (S := P.alg) _) x)
  map_comp φ ψ := CommRingCat.hom_ext <| RingHom.ext fun x ↦
    (AdicCompletion.mapₐ_mapₐ ψ.alg.toIntAlgHom _ φ.alg.toIntAlgHom _ x).symm

/-- The natural map from `R` to its `p`-adic completion. -/
@[expose, simps]
def toCompletion : algFunctor.{u, v} ⟶ completion p where
  app P := CommRingCat.ofHom (algebraMap P.alg _)
  naturality _ _ φ := CommRingCat.hom_ext <| RingHom.ext fun r ↦
    (AdicCompletion.mapₐ_of φ.alg.toIntAlgHom (span_natCast_le_comap (n := p)) r).symm

variable [Fact p.Prime]

/-- The Adams operation `ψ_p` of the base is a Frobenius lift. -/
theorem isFrobeniusLift_adams_base (P : EtaleLambdaPair.{u, v}) :
    IsFrobeniusLift p (P.base.lambda.adams ⟨p, (Fact.out : p.Prime).pos⟩) :=
  P.base.lambda.isFrobeniusLift_adams (p := ⟨p, (Fact.out : p.Prime).pos⟩)
    (Fact.out : p.Prime)

/-- The completed étale Frobenius of `R̂`, the unique Frobenius lift extending the Adams operation
`ψ_p` of `A`, is natural in the pair `(A, R)`. -/
@[expose, simps]
def completedFrobenius : completion.{u, v} p ⟶ completion p where
  app P := CommRingCat.ofHom ((P.isFrobeniusLift_adams_base p).completedEtaleFrobenius P.alg)
  naturality P Q φ := CommRingCat.hom_ext <| RingHom.ext fun x ↦
    ((P.isFrobeniusLift_adams_base p).semiconj_completedEtaleFrobenius_of_semiconj
      (Q.isFrobeniusLift_adams_base p) (φ.base.hom.map_adams _)
      (g := (AdicCompletion.mapₐ φ.alg.toIntAlgHom (span_natCast_le_comap (n := p))).toRingHom)
      (RingHom.ext fun a ↦
        (AdicCompletion.mapₐ_of φ.alg.toIntAlgHom (span_natCast_le_comap (n := p)) _).trans
          (congrArg (algebraMap Q.alg _) (φ.alg_algebraMap a))) x).symm

end TauCeti.EtaleLambdaPair
