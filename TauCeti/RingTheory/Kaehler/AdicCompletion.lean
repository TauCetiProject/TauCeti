/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Polynomial
public import TauCeti.RingTheory.Kaehler.FormallyEtale
import TauCeti.RingTheory.AdicCompletion.Pi
public import TauCeti.RingTheory.Derivation.AdicCompletion
public import Mathlib.RingTheory.AdicCompletion.Functoriality
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Bijective

/-!
# Continuous differentials of an adic completion

For a finitely generated ideal `I` of an `R`-algebra `A`, write `Â` for the completion.
The map on Kähler differentials becomes an isomorphism after completing both modules
along `I`. Thus one can compute continuous differentials on a presentation before
completion, even when the algebraic differentials of `Â` are much larger.

`KaehlerDifferential.adicCompletionEquiv` uses `Derivation.adicCompletion` for the
inverse and its uniqueness for the comparison on arbitrary elements of `Â`.

For a formally étale chart with a finite basis of differentials,
`KaehlerDifferential.adicCompletionChartEquiv` computes coordinates after completion.
For multivariate polynomials, `adicCompletionChartEquiv_of_D_mvPolynomial` gives the
partial derivatives. In one variable, `adicCompletionPolynomialEquiv` gives the formal
derivative and `tensorAdicCompletionPolynomialEquiv` allows arbitrary module coefficients.

These results apply, for example, to the completion of the localization of `ℤ_p[X]` at
`(p)` with fraction-field coefficients, the one-coordinate case of the horizontal
resolution in Kato, *Generalized explicit reciprocity laws* (1999), §§2.1.7–2.1.10.
-/

public section

noncomputable section

open AdicCompletion

namespace KaehlerDifferential

variable (R : Type*) [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
  {I : Ideal A} (hI : I.FG)

local notation "Â" => AdicCompletion I A
local notation "F" => AdicCompletion.map I (KaehlerDifferential.map R R A Â)

private def inverseMap :
    AdicCompletion I Ω[Â⁄R] →ₗ[Â] AdicCompletion I Ω[A⁄R] :=
  have := IsScalarTower.to₁₃₄ R A Â (AdicCompletion I Ω[A⁄R])
  have := AdicCompletion.isAdicComplete (M := Ω[A⁄R]) hI
  (ofCompletionLinearEquiv hI (AdicCompletion I Ω[A⁄R])).symm.toLinearMap ∘ₗ
    AdicCompletion.map I (((D R A).adicCompletion I).liftKaehlerDifferential.restrictScalars A)

private theorem inverseMap_of_D (x : Â) :
    inverseMap R hI (of I _ (D R Â x)) = (D R A).adicCompletion I x := by
  have := IsScalarTower.to₁₃₄ R A Â (AdicCompletion I Ω[A⁄R])
  simp [inverseMap, map_of]

private theorem left_inverseMap :
    (inverseMap R hI ∘ₗ F) = LinearMap.id := by
  apply LinearMap.restrictScalars_injective A
  have := AdicCompletion.isAdicComplete (M := Ω[A⁄R]) hI
  apply injective_comp_of_map_surjective (bijective_map_of hI).surjective
  apply Derivation.liftKaehlerDifferential_unique
  ext a
  simp [map_of, map_D, algebraMap_apply, inverseMap_of_D]

private theorem right_inverseMap :
    (F ∘ₗ inverseMap R hI) = LinearMap.id := by
  have := AdicCompletion.isAdicComplete (M := Ω[Â⁄R]) hI
  have := IsScalarTower.to₁₃₄ R A Â (AdicCompletion I Ω[Â⁄R])
  let j := ofCompletionLinearMap hI Ω[Â⁄R]
  suffices he : (F ∘ₗ inverseMap R hI) ∘ₗ j = j by
    apply LinearMap.restrictScalars_injective A
    apply injective_comp_of_map_surjective (bijective_map_of hI).surjective
    apply LinearMap.ext
    intro x
    simpa [j] using DFunLike.congr_fun he x
  apply Derivation.liftKaehlerDifferential_unique
  apply Derivation.adicCompletion_ext I hI
  intro a
  simp [j, inverseMap_of_D, map_of, map_D, algebraMap_apply]

/-- Completing the algebra before taking continuous differentials gives the same
module over the completed ring. Both completions of modules use the original ideal. -/
def adicCompletionEquiv :
    AdicCompletion I Ω[A⁄R] ≃ₗ[Â] AdicCompletion I Ω[Â⁄R] :=
  LinearEquiv.ofLinearMap F (inverseMap R hI) (right_inverseMap R hI) (left_inverseMap R hI)

/-- The forward comparison is the completion of the canonical map on differentials. -/
theorem adicCompletionEquiv_apply (x : AdicCompletion I Ω[A⁄R]) :
    adicCompletionEquiv R hI x =
      AdicCompletion.map I (KaehlerDifferential.map R R A Â) x := (rfl)

/-- The comparison sends an algebraic form to its image on the completed algebra. -/
@[simp]
theorem adicCompletionEquiv_of (ω : Ω[A⁄R]) :
    adicCompletionEquiv R hI (of I _ ω) = of I _ (KaehlerDifferential.map R R A Â ω) := by
  rw [adicCompletionEquiv_apply, map_of]

/-- On exact forms the inverse comparison is the extension of the universal derivation. -/
@[simp]
theorem adicCompletionEquiv_symm_of_D (x : Â) :
    (adicCompletionEquiv R hI).symm (of I _ (D R Â x)) = (D R A).adicCompletion I x :=
  inverseMap_of_D R hI x

/-- The comparison intertwines the extended derivation with the completed-ring differential. -/
@[simp]
theorem adicCompletionEquiv_adicCompletion_D (x : Â) :
    adicCompletionEquiv R hI ((D R A).adicCompletion I x) = of I _ (D R Â x) := by
  rw [← adicCompletionEquiv_symm_of_D R hI, LinearEquiv.apply_symm_apply]

section Chart

open Module TauCeti

variable (S : Type*) [CommRing S] [Algebra R S] [Algebra S A] [IsScalarTower R S A]
  [Algebra.FormallyEtale S A] {σ : Type*} [Finite σ]

/-- Coordinates of continuous one-forms in a finite differential basis of a formally
étale chart. -/
def adicCompletionChartEquiv (b : Basis σ S Ω[S⁄R]) :
    AdicCompletion I Ω[Â⁄R] ≃ₗ[Â] (σ → Â) := by
  classical
  letI := Fintype.ofFinite σ
  exact (adicCompletionEquiv R hI).symm ≪≫ₗ
    AdicCompletion.congr I (kaehlerBasisOfFormallyEtale R S A b).equivFun ≪≫ₗ
    piEquivOfFintype I (fun _ : σ ↦ A)

/-- A form from the chart retains its coordinates under the two scalar extensions. -/
@[simp]
theorem adicCompletionChartEquiv_of_map (b : Basis σ S Ω[S⁄R]) (ω : Ω[S⁄R]) (i : σ) :
    adicCompletionChartEquiv R hI S b
      (of I _ (KaehlerDifferential.map R R A Â (KaehlerDifferential.map R R S A ω))) i =
      algebraMap A Â (algebraMap S A (b.repr ω i)) := by
  rw [← adicCompletionEquiv_of R hI]
  classical
  let := Fintype.ofFinite σ
  -- The pointwise module on σ → Â uses multiplication, definitionally the
  -- completion action on each factor in piEquivOfFintype.
  let e := (kaehlerBasisOfFormallyEtale R S A b).equivFun
  change piEquivOfFintype I (fun _ : σ ↦ A) (AdicCompletion.congr I e
    ((adicCompletionEquiv R hI).symm (adicCompletionEquiv R hI _))) i = _
  rw [LinearEquiv.symm_apply_apply, AdicCompletion.congr_apply, map_of,
    piEquivOfFintype_apply, pi_of]
  simp [e, Basis.equivFun_apply, kaehlerBasisOfFormallyEtale_repr_map, algebraMap_apply]

/-- A single coordinate scales the corresponding completed chart form. -/
-- Keep this as a named rewrite so simp can cancel the chart with its inverse on single vectors.
theorem adicCompletionChartEquiv_symm_single [DecidableEq σ] (b : Basis σ S Ω[S⁄R])
    (i : σ) (x : Â) :
    (adicCompletionChartEquiv R hI S b).symm (Pi.single i x) =
      x • of I _ (KaehlerDifferential.map R R A Â (KaehlerDifferential.map R R S A (b i))) := by
  rw [LinearEquiv.symm_apply_eq, map_smul]
  ext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

open MvPolynomial in
/-- In a finite polynomial chart the coordinates of an exact polynomial form are
the partial derivatives. -/
@[simp]
theorem adicCompletionChartEquiv_of_D_mvPolynomial [Algebra (MvPolynomial σ R) A]
    [IsScalarTower R (MvPolynomial σ R) A] [Algebra.FormallyEtale (MvPolynomial σ R) A]
    (f : MvPolynomial σ R) (i : σ) :
    adicCompletionChartEquiv R hI (MvPolynomial σ R) (mvPolynomialBasis R σ)
      (of I _ (D R Â (algebraMap A Â (algebraMap (MvPolynomial σ R) A f)))) i =
      algebraMap A Â (algebraMap (MvPolynomial σ R) A (pderiv i f)) := by
  simpa only [map_D, mvPolynomialBasis_repr_apply] using
    adicCompletionChartEquiv_of_map R hI _ (mvPolynomialBasis R σ) (D R _ f) i

end Chart

open Polynomial TensorProduct Module

variable [Algebra R[X] A] [IsScalarTower R R[X] A] [Algebra.FormallyEtale R[X] A]

/-- In a formally étale polynomial chart, continuous differentials are free on the
differential of the coordinate. This includes completion after localizing at a prime. -/
def adicCompletionPolynomialEquiv : AdicCompletion I Ω[Â⁄R] ≃ₗ[Â] Â :=
  adicCompletionChartEquiv R hI R[X]
    ((Basis.singleton Unit R[X]).map (polynomialEquiv R).symm) ≪≫ₗ
    LinearEquiv.funUnique Unit Â Â

/-- The coefficient of the differential of a polynomial is its formal derivative. -/
@[simp]
theorem adicCompletionPolynomialEquiv_of_D (f : R[X]) :
    adicCompletionPolynomialEquiv R hI
      (of I _ (D R Â (algebraMap A Â (algebraMap R[X] A f)))) =
      algebraMap A Â (algebraMap R[X] A (derivative f)) := by
  simpa [adicCompletionPolynomialEquiv, LinearEquiv.funUnique_apply, map_D,
    Basis.singleton_repr, polynomialEquiv_D] using
    adicCompletionChartEquiv_of_map R hI R[X]
      ((Basis.singleton Unit R[X]).map (polynomialEquiv R).symm) (D R _ f) ()

/-- The inverse sends a coefficient to the corresponding multiple of the coordinate form. -/
@[simp]
theorem adicCompletionPolynomialEquiv_symm_apply (x : Â) :
    (adicCompletionPolynomialEquiv R hI).symm x =
      x • of I _ (D R Â (algebraMap A Â (algebraMap R[X] A X))) := by
  apply (adicCompletionPolynomialEquiv R hI).injective
  simp

variable (M : Type*) [AddCommMonoid M] [Module (AdicCompletion I A) M]

/-- Tensoring with the coordinate form identifies any coefficient module with the
corresponding module of continuous one-forms. For a domain `Â`, one can take `M`
to be its fraction field. -/
def tensorAdicCompletionPolynomialEquiv :
    M ≃ₗ[Â] M ⊗[Â] AdicCompletion I Ω[Â⁄R] :=
  (TensorProduct.rid Â M).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl Â M) (adicCompletionPolynomialEquiv R hI).symm

@[simp]
theorem tensorAdicCompletionPolynomialEquiv_apply (m : M) :
    tensorAdicCompletionPolynomialEquiv R hI M m =
      m ⊗ₜ[Â] of I _ (D R Â (algebraMap A Â (algebraMap R[X] A X))) := by
  simp [tensorAdicCompletionPolynomialEquiv]

/-- The inverse multiplies the coefficient by the coordinate of the form. -/
@[simp]
theorem tensorAdicCompletionPolynomialEquiv_symm_tmul (m : M) (ω : AdicCompletion I Ω[Â⁄R]) :
    (tensorAdicCompletionPolynomialEquiv R hI M).symm (m ⊗ₜ[Â] ω) =
      adicCompletionPolynomialEquiv R hI ω • m := by
  simp [tensorAdicCompletionPolynomialEquiv]

include hI in
/-- Every form with coefficients is uniquely a tensor with the coordinate form. -/
theorem bijective_tmul_of_D_X :
    Function.Bijective fun m : M ↦
      m ⊗ₜ[Â] of I _ (D R Â (algebraMap A Â (algebraMap R[X] A X))) := by
  simp_rw [← tensorAdicCompletionPolynomialEquiv_apply R hI M]
  exact (tensorAdicCompletionPolynomialEquiv R hI M).bijective

end KaehlerDifferential
