/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Unramified.LocalStructure
public import TauCeti.RingTheory.Derivation.Order.Basic
import TauCeti.RingTheory.Kaehler.FormallySmooth
import TauCeti.RingTheory.Kaehler.Polynomial
import TauCeti.RingTheory.Smooth.Regular

/-!
# An étale coordinate in an iterated derivative ideal

A derivative that is nonzero modulo the prime makes the corresponding equation a smooth
coordinate. Taking étale coordinates relative to that equation completes the chart.
-/

public section

open Function

namespace Ideal

variable (k : Type*) [Field k] [CharZero k]
  {A : Type*} [CommRing A] [Algebra k A] [Algebra.Smooth k A]

/-- In a smooth algebra over a field of characteristic zero, at a prime where the ideal has order
`n + 1`, an element of its `n`-fold derivative ideal extends to étale coordinates after a
principal localization away from that prime. The distinguished coordinate is the variable
of the coefficient polynomial ring. -/
theorem exists_etaleCoordinates_mem_iterate_derivativeIdeal (I : Ideal A) (p : PrimeSpectrum A)
    (n : ℕ) (hI : I.orderAt p = (n + 1 : ℕ)) :
    ∃ h ∈ (Ideal.derivativeIdeal k)^[n] I, ∃ f ∉ p.asIdeal, ∃ d : ℕ,
      ∃ φ : MvPolynomial (Fin d) (Polynomial k) →ₐ[k] Localization.Away f,
        φ.toRingHom.Etale ∧ φ (MvPolynomial.C Polynomial.X) = algebraMap A _ h := by
  have : IsRegularRing A := TauCeti.IsRegularRing.of_smooth (R := k)
  have horder : ((derivativeIdeal k)^[n] I).orderAt p = 1 := by
    rw [orderAt_derivativeIdeal_iterate k, hI, ← ENat.natCast_sub]
    exact_mod_cast (show n + 1 - n = 1 by omega)
  obtain ⟨h, hh, D, hD⟩ :=
    ((derivativeIdeal k)^[n] I).exists_mem_derivation_notMem_of_orderAt_eq_one k p horder
  let ψ : Polynomial k →ₐ[k] A := Polynomial.aeval h
  let : Algebra (Polynomial k) A := ψ.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) A :=
    .of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  have hX : algebraMap (Polynomial k) A Polynomial.X = h := Polynomial.aeval_X _
  have : Algebra.IsSmoothAt (Polynomial k) p.asIdeal :=
    Ideal.isSmoothAt_of_derivation_notMem (R := k) p.asIdeal Polynomial.X
      (KaehlerDifferential.span_singleton_D_X k) D (by rwa [hX])
  have : Algebra.FiniteType (Polynomial k) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (Polynomial k) A
  have : Algebra.FinitePresentation (Polynomial k) A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f, hf, d, alg, hTower, hEtale⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := Polynomial k) (p := p.asIdeal)
  let : Algebra (MvPolynomial (Fin d) (Polynomial k)) (Localization.Away f) := alg
  have : IsScalarTower k (Polynomial k) (Localization.Away f) :=
    IsScalarTower.to₁₂₄ k (Polynomial k) A (Localization.Away f)
  have : IsScalarTower k (MvPolynomial (Fin d) (Polynomial k)) (Localization.Away f) :=
    IsScalarTower.to₁₃₄ k (Polynomial k) _ (Localization.Away f)
  let φ : MvPolynomial (Fin d) (Polynomial k) →ₐ[k] Localization.Away f :=
    IsScalarTower.toAlgHom k _ _
  refine ⟨h, hh, f, hf, d, φ, ?_, ?_⟩
  · exact RingHom.etale_algebraMap.mpr inferInstance
  · calc
      φ (MvPolynomial.C Polynomial.X) = algebraMap (Polynomial k) _ Polynomial.X :=
        (IsScalarTower.algebraMap_apply (Polynomial k) (MvPolynomial (Fin d) (Polynomial k))
          (Localization.Away f) Polynomial.X).symm
      _ = algebraMap A _ h := by rw [IsScalarTower.algebraMap_apply (Polynomial k) A, hX]

end Ideal
