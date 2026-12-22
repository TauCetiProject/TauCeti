/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Scalar extension of homogeneous symmetric polynomials

The scalar-extension comparison for symmetric polynomials restricts to a linear equivalence
in every homogeneous degree. Thus extending the coefficients of a homogeneous decoration
does not introduce relations or additional homogeneous generators, even in positive
characteristic. Its Schur coordinates are obtained by extending coefficients in the original
Schur basis. These statements concern the polynomial grading, with the coefficient rings
placed in degree zero; doubling that grading gives the usual quantum degrees.

We use the finite-alphabet Schur bases `TauCeti.schurPolyBasis` and Mathlib's
`Module.Basis.baseChange`. The Schur convention is Macdonald's
*Symmetric Functions and Hall Polynomials*, Chapter I, §3.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial TensorProduct

variable (σ R S : Type*) [Fintype σ] [CommRing R] [CommRing S] [Algebra R S] (n : ℕ)

/-- Extension of scalars on the symmetric homogeneous polynomials of degree `n`.
The comparison identifies the scalar-extended Schur basis with the Schur basis over `S`. -/
def symmetricHomogeneousBaseChangeEquiv :
    S ⊗[R] symmetricHomogeneousSubmodule σ R n ≃ₗ[S]
      symmetricHomogeneousSubmodule σ S n :=
  ((schurPolyBasis σ R n).baseChange S).equiv (schurPolyBasis σ S n) (Equiv.refl _)

/-- The degreewise comparison agrees with coefficient extension in the full polynomial ring. -/
theorem coe_symmetricHomogeneousBaseChangeEquiv
    (z : S ⊗[R] symmetricHomogeneousSubmodule σ R n) :
    (symmetricHomogeneousBaseChangeEquiv σ R S n z : MvPolynomial σ S) =
      algebraTensorAlgEquiv R S
        (TensorProduct.AlgebraTensorModule.lTensor S S
          (symmetricHomogeneousSubmodule σ R n).subtype z) := by
  have h : (symmetricHomogeneousSubmodule σ S n).subtype.comp
      (symmetricHomogeneousBaseChangeEquiv σ R S n).toLinearMap =
      (algebraTensorAlgEquiv R S).toLinearMap.comp
        (TensorProduct.AlgebraTensorModule.lTensor S S
          (symmetricHomogeneousSubmodule σ R n).subtype) := by
    apply ((schurPolyBasis σ R n).baseChange S).ext
    intro i
    simp only [LinearMap.comp_apply, symmetricHomogeneousBaseChangeEquiv,
      LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.refl_apply]
    simp [coe_schurPolyBasis, map_schurPoly]
  exact LinearMap.congr_fun h z

/-- A homogeneous pure tensor extends its polynomial coefficientwise. -/
@[simp] theorem symmetricHomogeneousBaseChangeEquiv_tmul (s : S)
    (p : symmetricHomogeneousSubmodule σ R n) :
    (symmetricHomogeneousBaseChangeEquiv σ R S n (s ⊗ₜ[R] p) : MvPolynomial σ S) =
      s • MvPolynomial.map (algebraMap R S) (p : MvPolynomial σ R) := by
  rw [coe_symmetricHomogeneousBaseChangeEquiv]
  simp

/-- The inverse degreewise comparison sends coefficientwise extension to the corresponding
pure tensor. -/
@[simp] theorem symmetricHomogeneousBaseChangeEquiv_symm_map
    (p : symmetricHomogeneousSubmodule σ R n) :
    (symmetricHomogeneousBaseChangeEquiv σ R S n).symm
      ⟨MvPolynomial.map (algebraMap R S) p,
        mem_symmetricHomogeneousSubmodule.mpr
          ⟨(mem_symmetricHomogeneousSubmodule.mp p.property).1.map _,
            (mem_symmetricHomogeneousSubmodule.mp p.property).2.map _⟩⟩ = 1 ⊗ₜ[R] p := by
  apply (symmetricHomogeneousBaseChangeEquiv σ R S n).injective
  apply Subtype.ext
  simp

/-- The scalar-extended Schur coordinates of a homogeneous pure tensor are obtained by
extending the original coordinates and multiplying by its scalar. -/
@[simp] theorem schurPolyBasis_repr_symmetricHomogeneousBaseChangeEquiv_tmul (s : S)
    (p : symmetricHomogeneousSubmodule σ R n)
    (μ : {ν : n.Partition // ν.parts.card ≤ Fintype.card σ}) :
    (schurPolyBasis σ S n).repr
      (symmetricHomogeneousBaseChangeEquiv σ R S n (s ⊗ₜ[R] p)) μ =
      s * algebraMap R S ((schurPolyBasis σ R n).repr p μ) := by
  simp [symmetricHomogeneousBaseChangeEquiv, Module.Basis.equiv, Algebra.smul_def,
    mul_comm]

end TauCeti
