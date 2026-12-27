/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.PadicCompletion
public import TauCeti.RingTheory.Etale.FrobeniusLift
public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Basic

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

* `TauCeti.EtaleLambdaPair.completion p`: the functor `(A, R) ↦ R̂`, the `p`-adic completion functor
  `CommRingCat.padicCompletion p` applied to `R`.
* `TauCeti.EtaleLambdaPair.toCompletion p`: the natural map `R → R̂`.
* `TauCeti.EtaleLambdaPair.completedFrobenius p`: the Frobenius of `R̂`, as a natural
  transformation.

## Main results

* `TauCeti.EtaleLambdaPair.mapₐ_completedEtaleFrobenius`: its naturality on elements.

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
@[expose, simps! obj]
def completion : EtaleLambdaPair.{u, v} ⥤ CommRingCat.{v} :=
  algFunctor ⋙ CommRingCat.padicCompletion p

/-- The completion of a morphism of pairs is the map of completions `AdicCompletion.mapₐ` of its
second component. -/
theorem completion_map_hom {P Q : EtaleLambdaPair.{u, v}} (φ : P ⟶ Q) :
    ((completion p).map φ).hom =
      (AdicCompletion.mapₐ φ.alg.toIntAlgHom (span_natCast_le_comap (n := p))).toRingHom :=
  -- By definition, `algFunctor.map φ` is given by `φ.alg`.
  CommRingCat.padicCompletion_map_hom p (algFunctor.map φ)

/-- The completion of a morphism of pairs extends its second component. -/
@[simp]
theorem completion_map_algebraMap {P Q : EtaleLambdaPair.{u, v}} (φ : P ⟶ Q) (r : P.alg) :
    ((completion p).map φ).hom (algebraMap P.alg (AdicCompletion (span {(p : P.alg)}) P.alg) r) =
      algebraMap Q.alg (AdicCompletion (span {(p : Q.alg)}) Q.alg) (φ.alg r) :=
  -- By definition, `algFunctor.map φ` is given by `φ.alg`.
  CommRingCat.padicCompletion_map_algebraMap p (algFunctor.map φ) r

/-- The natural map from `R` to its `p`-adic completion. -/
def toCompletion : algFunctor.{u, v} ⟶ completion p where
  app P := (CommRingCat.toPadicCompletion p).app (algFunctor.obj P)
  -- By definition, `completion p` is `algFunctor` followed by `CommRingCat.padicCompletion p`.
  naturality _ _ φ := (CommRingCat.toPadicCompletion p).naturality (algFunctor.map φ)

@[simp]
theorem toCompletion_app (P : EtaleLambdaPair.{u, v}) :
    (toCompletion p).app P =
      CommRingCat.ofHom (algebraMap P.alg (AdicCompletion (span {(p : P.alg)}) P.alg)) :=
  -- By definition, `toCompletion p` at `(A, R)` is `CommRingCat.toPadicCompletion p` at `R`.
  CommRingCat.toPadicCompletion_app p (algFunctor.obj P)

variable [Fact p.Prime]

/-- The Adams operation `ψ_p` of the base is a Frobenius lift. -/
theorem isFrobeniusLift_adams_base (P : EtaleLambdaPair.{u, v}) :
    IsFrobeniusLift p (P.base.lambda.adams ⟨p, (Fact.out : p.Prime).pos⟩) :=
  P.base.lambda.isFrobeniusLift_adams (p := ⟨p, (Fact.out : p.Prime).pos⟩)
    (Fact.out : p.Prime)

/-- Naturality of the completed étale Frobenius on elements: the completion of the ring homomorphism
`R → R'` in a morphism of pairs commutes with the Frobenius maps. -/
theorem mapₐ_completedEtaleFrobenius {P Q : EtaleLambdaPair.{u, v}} (φ : P ⟶ Q)
    (x : AdicCompletion (span {(p : P.alg)}) P.alg) :
    AdicCompletion.mapₐ φ.alg.toIntAlgHom (span_natCast_le_comap (n := p))
        ((P.isFrobeniusLift_adams_base p).completedEtaleFrobenius P.alg x) =
      (Q.isFrobeniusLift_adams_base p).completedEtaleFrobenius Q.alg
        (AdicCompletion.mapₐ φ.alg.toIntAlgHom (span_natCast_le_comap (n := p)) x) :=
  (P.isFrobeniusLift_adams_base p).semiconj_completedEtaleFrobenius_of_semiconj
    (Q.isFrobeniusLift_adams_base p) (φ.base.hom.map_adams _)
    (g := (AdicCompletion.mapₐ φ.alg.toIntAlgHom (span_natCast_le_comap (n := p))).toRingHom)
    (RingHom.ext fun a ↦ (AdicCompletion.mapₐ_of φ.alg.toIntAlgHom _ _).trans
      (congrArg (algebraMap Q.alg (AdicCompletion (span {(p : Q.alg)}) Q.alg))
        (φ.alg_algebraMap a))) x

/-- The completed étale Frobenius of `R̂`, the unique Frobenius lift extending the Adams operation
`ψ_p` of `A`, is natural in the pair `(A, R)`. -/
def completedFrobenius : completion.{u, v} p ⟶ completion p where
  app P := CommRingCat.ofHom ((P.isFrobeniusLift_adams_base p).completedEtaleFrobenius P.alg)
  -- By definition, a composite in `CommRingCat` is the composite of the ring homomorphisms.
  naturality _ _ φ := CommRingCat.hom_ext <| RingHom.ext fun x ↦
    (congrArg _ (RingHom.congr_fun (completion_map_hom p φ) x)).trans <|
      (mapₐ_completedEtaleFrobenius p φ x).symm.trans
        (RingHom.congr_fun (completion_map_hom p φ) _).symm

@[simp]
theorem completedFrobenius_app (P : EtaleLambdaPair.{u, v}) :
    (completedFrobenius p).app P =
      CommRingCat.ofHom ((P.isFrobeniusLift_adams_base p).completedEtaleFrobenius P.alg) :=
  (rfl)

end TauCeti.EtaleLambdaPair
