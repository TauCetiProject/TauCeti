/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Scaling and the origin for homogeneous ideals

Scaling a common zero of a homogeneous ideal `I` gives another common zero
(`Ideal.IsHomogeneous.aeval_smul_eq_zero`). This also applies to the images of the
variables under an algebra homomorphism that vanishes on `I`
(`Ideal.IsHomogeneous.aeval_smul_comp_X_eq_zero`). If a linear form `ℓ` has invertible
value there, scaling by its inverse gives a zero of `I ⊔ Ideal.span {ℓ - 1}` in the
affine chart `ℓ = 1` (`Ideal.IsHomogeneous.sup_span_le_ker_aeval`).

A proper homogeneous ideal over a semifield contains no polynomial with nonzero
constant term. Over a field, its minimal primes are homogeneous by
`Ideal.IsHomogeneous.of_mem_minimalPrimes`, so every irreducible component of
the corresponding affine cone contains the origin.
-/

public section

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Ideal.IsHomogeneous

/-- If every member of a homogeneous ideal vanishes at a tuple `v` of elements of an algebra, every
member vanishes at each multiple of `v`. -/
theorem aeval_smul_eq_zero {σ R S A : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring A] [Algebra R A] [Algebra S A]
    {I : Ideal (MvPolynomial σ R)} (hI : I.IsHomogeneous (homogeneousSubmodule σ R))
    {v : σ → A} (hv : ∀ f ∈ I, aeval v f = 0) (c : S) {f : MvPolynomial σ R} (hf : f ∈ I) :
    aeval (c • v) f = 0 := by
  rw [← sum_homogeneousComponent f, map_sum]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [(homogeneousComponent_isHomogeneous d f).aeval_smul_of_algebra,
    hv _ (homogeneousComponent_mem_of_mem hI hf d), smul_zero]

variable {σ : Type*}

/-- Scaling the images of the variables preserves vanishing on a homogeneous ideal. -/
theorem aeval_smul_comp_X_eq_zero {R S A : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring A] [Algebra R A] [Algebra S A]
    {I : Ideal (MvPolynomial σ R)} (hI : I.IsHomogeneous (homogeneousSubmodule σ R))
    (ψ : MvPolynomial σ R →ₐ[R] A) (hψ : ∀ f ∈ I, ψ f = 0) (c : S)
    {f : MvPolynomial σ R} (hf : f ∈ I) : aeval (c • fun j ↦ ψ (X j)) f = 0 :=
  hI.aeval_smul_eq_zero (fun g hg ↦ (AlgHom.congr_fun (aeval_unique ψ) g).symm.trans (hψ g hg)) c hf

/-- Normalizing the images of the variables by a linear form kills both the homogeneous
ideal and the equation setting that form to one. -/
theorem sup_span_le_ker_aeval {R A : Type*} [CommRing R] [CommSemiring A] [Algebra R A]
    {I : Ideal (MvPolynomial σ R)} (hI : I.IsHomogeneous (homogeneousSubmodule σ R))
    (ψ : MvPolynomial σ R →ₐ[R] A) (hψ : ∀ f ∈ I, ψ f = 0)
    {ℓ : MvPolynomial σ R} (hℓ : ℓ.IsHomogeneous 1) {w : A} (hw : ψ ℓ * w = 1) :
    I ⊔ Ideal.span {ℓ - 1} ≤ RingHom.ker (aeval (R := R) (w • fun j ↦ ψ (X j)) :
      MvPolynomial σ R →+* A) := by
  refine sup_le (fun _ hg ↦ RingHom.mem_ker.mpr (hI.aeval_smul_comp_X_eq_zero ψ hψ w hg)) ?_
  rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.coe_coe]
  -- Keep subtraction in the source since the target is only a semiring.
  have h : aeval (R := R) (w • fun j ↦ ψ (X j)) ℓ = 1 := by
    simp [hℓ.aeval_smul_comp_X, mul_comm w, hw]
  rw [sub_eq_add_neg, map_add, h, ← map_one (aeval (R := R) (w • fun j ↦ ψ (X j))),
    ← map_add, add_neg_cancel, map_zero]


/-- A proper homogeneous ideal over a semifield vanishes at the origin. -/
theorem le_idealOfVars {k : Type*} [Semifield k] {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (hne : I ≠ ⊤) :
    I ≤ idealOfVars σ k := by
  rw [← ker_constantCoeff]
  intro p hp
  rw [RingHom.mem_ker]
  by_contra h
  have hc := homogeneousComponent_mem_of_mem hI hp 0
  rw [homogeneousComponent_zero, ← constantCoeff_eq] at hc
  exact hne (I.eq_top_of_isUnit_mem hc ((isUnit_iff_ne_zero.mpr h).map C))

variable {k : Type*} [Field k] {I J : Ideal (MvPolynomial σ k)}

/-- Every irreducible component of a homogeneous cone contains the origin. -/
theorem le_idealOfVars_of_mem_minimalPrimes (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (hJ : J ∈ I.minimalPrimes) : J ≤ idealOfVars σ k :=
  (hI.of_mem_minimalPrimes hJ).le_idealOfVars hJ.isPrime.ne_top

end Ideal.IsHomogeneous
