/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Node.Branches
public import TauCeti.RingTheory.Node.Completed
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import TauCeti.RingTheory.AdicCompletion.Localization
import TauCeti.RingTheory.AdicCompletion.Quotient
import Mathlib.RingTheory.MvPowerSeries.Equiv

/-!
# Completion of a nodal chart

Over a Noetherian ring, completing the polynomial node `xy = a` along its two coordinate
functions gives the quotient of the power series ring by the same equation. For the split
node over a field, this also computes the completed local ring at the origin.

## Main results

* `adicCompletionJacobianIdealEquiv` identifies the completion along the coordinate ideal.
* `completionAtOriginEquiv` identifies the completed local ring at the split origin.

## References

* The Stacks Project, Lemma 10.97.1 (Tag 00MA), for exactness of Noetherian completion.
  The proof of Lemma 23.8.2 (Tag 09Q0) applies it to a localized quotient.
* The Stacks Project, Proposition 10.9.14 (Tag 00CT), for localization of the finite quotients.
* The Stacks Project, Lemma 53.19.11 (Tag 0CBW), for the split-node completed local ring.
-/

public section

namespace TauCeti.NodeAlgebra

open AdicCompletion

noncomputable section

variable {R : Type*} [CommRing R] (a : R)

private abbrev equation :=
  MvPolynomial.X (R := R) (σ := Fin 2) 0 * MvPolynomial.X 1 - MvPolynomial.C a

private def polynomialQuotientEquiv :
    (MvPolynomial (Fin 2) R ⧸ Ideal.span {equation a}) ≃ₐ[R] NodeAlgebra R a :=
  (Ideal.quotientEquivAlgOfEq R ((AlgHom.ker_coe (mk a)).trans (ker_mk a)).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (mk_surjective a))

@[simp]
private theorem polynomialQuotientEquiv_mk (p : MvPolynomial (Fin 2) R) :
    polynomialQuotientEquiv a (Ideal.Quotient.mk _ p) = mk a p := by
  rw [polynomialQuotientEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]

private theorem map_polynomialVariableIdeal :
    (MvPolynomial.idealOfVars (Fin 2) R).map (mk a).toRingHom = jacobianIdeal a := by
  simp only [MvPolynomial.idealOfVars, Ideal.map_span, jacobianIdeal_def]
  congr 1
  ext s
  simp [Fin.exists_fin_two, eq_comm]

private abbrev PolynomialCompletion (R : Type*) [CommRing R] :=
  AdicCompletion (MvPolynomial.idealOfVars (Fin 2) R) (MvPolynomial (Fin 2) R)

private def completedPolynomialQuotientEquiv :
    CompletedNodeAlgebra R a ≃ₐ[R]
      (PolynomialCompletion R ⧸
        (Ideal.span {equation a}).map (algebraMap (MvPolynomial (Fin 2) R)
          (PolynomialCompletion R))) :=
  (Ideal.quotientEquivAlg _ _ (MvPowerSeries.toAdicCompletionAlgEquiv (Fin 2) R) (by
    simp only [Ideal.map_span, Set.image_singleton]
    congr 2
    have hcoe : (equation a : MvPowerSeries (Fin 2) R) =
        MvPowerSeries.X 0 * MvPowerSeries.X 1 - MvPowerSeries.C a := by
      rw [equation, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_mul]
      simp
    rw [← hcoe]
    exact (MvPowerSeries.toAdicCompletion_coe (equation a)).symm)).restrictScalars R

private theorem map_polynomialVariableIdeal_quotient :
    ((MvPolynomial.idealOfVars (Fin 2) R).map (Ideal.Quotient.mk (Ideal.span {equation a}))).map
      (polynomialQuotientEquiv a) = jacobianIdeal a := by
  rw [← Ideal.map_coe (f := polynomialQuotientEquiv a), Ideal.map_map]
  have h : ((polynomialQuotientEquiv a :
      (MvPolynomial (Fin 2) R ⧸ Ideal.span {equation a}) →+* NodeAlgebra R a).comp
      (Ideal.Quotient.mk _)) = (mk a).toRingHom :=
    RingHom.ext fun p ↦ polynomialQuotientEquiv_mk a p
  rw [h, map_polynomialVariableIdeal]

private def completedNodeToJacobianCompletion [IsNoetherianRing R] :
    CompletedNodeAlgebra R a ≃ₐ[R] AdicCompletion (jacobianIdeal a) (NodeAlgebra R a) :=
  (completedPolynomialQuotientEquiv a).trans
    (((quotientEquiv (MvPolynomial.idealOfVars (Fin 2) R)
      (Ideal.span {equation a})).restrictScalars R).trans
      (congrₐ (polynomialQuotientEquiv a) (map_polynomialVariableIdeal_quotient a)))

/-- Completing `R[x,y] / (xy-a)` at `(x,y)` gives `R⟦x,y⟧ / (xy-a)`. -/
def adicCompletionJacobianIdealEquiv [IsNoetherianRing R] :
    AdicCompletion (jacobianIdeal a) (NodeAlgebra R a) ≃ₐ[R] CompletedNodeAlgebra R a :=
  (completedNodeToJacobianCompletion a).symm

/-- The comparison sends the completed image of each coordinate to the corresponding
coordinate in the power series quotient. -/
@[simp]
theorem adicCompletionJacobianIdealEquiv_of_coord [IsNoetherianRing R] (i : Fin 2) :
    adicCompletionJacobianIdealEquiv a (of _ _ (coord a i)) = CompletedNodeAlgebra.coord a i := by
  apply (completedNodeToJacobianCompletion a).injective
  simp only [adicCompletionJacobianIdealEquiv, AlgEquiv.apply_symm_apply]
  rw [← CompletedNodeAlgebra.mk_X]
  simp only [completedNodeToJacobianCompletion, AlgEquiv.trans_apply,
    completedPolynomialQuotientEquiv, AlgEquiv.restrictScalars_apply, Ideal.quotientEquivAlg_mk,
    ← MvPolynomial.coe_X, MvPowerSeries.toAdicCompletionAlgEquiv_apply,
    MvPowerSeries.toAdicCompletion_coe, quotientEquiv_mk_of, congrₐ_of,
    polynomialQuotientEquiv_mk, mk_X]

/-- The inverse comparison sends each power series coordinate to its completed image. -/
@[simp]
theorem adicCompletionJacobianIdealEquiv_symm_coord [IsNoetherianRing R] (i : Fin 2) :
    (adicCompletionJacobianIdealEquiv a).symm (CompletedNodeAlgebra.coord a i) =
      of _ _ (coord a i) := by
  rw [AlgEquiv.symm_apply_eq, adicCompletionJacobianIdealEquiv_of_coord]

variable (k : Type*) [Field k]

variable (A : Type*) [CommRing A] [IsLocalRing A]
  [Algebra (NodeAlgebra k 0) A] [IsLocalization.AtPrime A (RingHom.ker (origin k).toRingHom)]
  [Algebra k A] [IsScalarTower k (NodeAlgebra k 0) A]

private theorem map_refl_origin :
    (RingHom.ker (origin k).toRingHom).map
      (AlgEquiv.refl : NodeAlgebra k 0 ≃ₐ[k] NodeAlgebra k 0) = jacobianIdeal (0 : k) := by
  -- The ring map of the identity algebra equivalence is the identity.
  change (RingHom.ker (origin k).toRingHom).map (RingHom.id _) = _
  rw [Ideal.map_id, ker_origin]

/-- The completed local ring at the origin of the split node is the power series quotient
`k⟦x,y⟧ / (xy)`. The comparison applies to any localization at the origin, including the
structure-sheaf stalk of the affine chart. -/
def completionAtOriginEquiv :
    AdicCompletion (IsLocalRing.maximalIdeal A) A ≃ₐ[k] CompletedNodeAlgebra k 0 :=
  ((equivMaximalIdealOfAtPrime (RingHom.ker (origin k).toRingHom) A).symm.restrictScalars k).trans
    ((congrₐ AlgEquiv.refl (map_refl_origin k)).trans (adicCompletionJacobianIdealEquiv (0 : k)))

/-- The local completion comparison sends the localized coordinates to the corresponding
power series coordinates. -/
@[simp]
theorem completionAtOriginEquiv_of_coord (i : Fin 2) :
    completionAtOriginEquiv k A
      (of _ _ (algebraMap (NodeAlgebra k 0) A (coord (0 : k) i))) =
        CompletedNodeAlgebra.coord (0 : k) i := by
  rw [completionAtOriginEquiv, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply]
  rw [← equivMaximalIdealOfAtPrime_of (RingHom.ker (origin k).toRingHom) A (coord (0 : k) i),
    AlgEquiv.symm_apply_apply, AlgEquiv.trans_apply, congrₐ_of]
  exact adicCompletionJacobianIdealEquiv_of_coord (0 : k) i

/-- The inverse local completion comparison sends each power series coordinate to the
completed image of its localization. -/
@[simp↓]
theorem completionAtOriginEquiv_symm_coord (i : Fin 2) :
    (completionAtOriginEquiv k A).symm (CompletedNodeAlgebra.coord (0 : k) i) =
      of _ _ (algebraMap (NodeAlgebra k 0) A (coord (0 : k) i)) := by
  rw [AlgEquiv.symm_apply_eq, completionAtOriginEquiv_of_coord]

end

end TauCeti.NodeAlgebra
