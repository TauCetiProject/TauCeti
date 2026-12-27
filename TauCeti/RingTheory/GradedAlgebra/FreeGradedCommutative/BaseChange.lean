/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.FreeGradedCommutative
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Scalar extension of free graded-commutative algebras

The ordered monomials in the extended generators are the scalar extension of the original
monomial basis. Thus one can transport a free presentation without assuming flatness or
invertibility of two.
-/

public section

open TensorProduct

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (S : Type*) [CommRing S] [Algebra R S]
  {ι : Type*} [LinearOrder ι] {𝒜 : ℤ → Submodule R A} {x : ι → A} {deg : ι → ℕ}

/-- Scalar extension preserves freeness on the same ordered family, with unchanged degrees. -/
theorem IsFreeGradedCommutative.baseChange (hx : IsFreeGradedCommutative 𝒜 x deg) :
    IsFreeGradedCommutative (fun p => (𝒜 p).baseChange S) (fun i => 1 ⊗ₜ[R] x i) deg := by
  let φ : A →ₐ[R] S ⊗[R] A := Algebra.TensorProduct.includeRight
  have hφ : φ ∘ x = fun i => (1 : S) ⊗ₜ[R] x i :=
    funext fun i => Algebra.TensorProduct.includeRight_apply (x i)
  have hb : ⇑(hx.basis.baseChange S) =
      fun f : ExponentVector deg => standardMonomial (fun i => (1 : S) ⊗ₜ[R] x i) f.val := by
    funext f
    rw [Module.Basis.baseChange_apply, hx.basis_apply, ← hφ, ← map_standardMonomial]
    exact (Algebra.TensorProduct.includeRight_apply _).symm
  refine ⟨fun i => Submodule.tmul_mem_baseChange_of_mem 1 (hx.mem i), ?_, ?_, ?_⟩
  · intro i j
    simpa only [map_mul, Units.smul_def, map_zsmul, φ, Algebra.TensorProduct.includeRight_apply]
      using congrArg φ (hx.mul_comm i j)
  · exact hb ▸ (hx.basis.baseChange S).linearIndependent
  · exact hb ▸ (hx.basis.baseChange S).span_eq

end TauCeti
