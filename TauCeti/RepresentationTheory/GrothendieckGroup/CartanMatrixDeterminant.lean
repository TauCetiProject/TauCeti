/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import TauCeti.RepresentationTheory.GrothendieckGroup.CartanMatrix

/-!
# The determinant consequence of a Gram form for the Cartan matrix

Let `R` be an Artinian ring with exhaustive families `(P i)` of indecomposable projective
modules and `(S i)` of simple modules, indexed by a finite type `I`, with `P i` a projective
cover of `S i`. If the Cartan matrix of these families is a Gram matrix `C = D.transpose * D` for an
integer matrix `D` — as Brauer reciprocity asserts for the decomposition matrix of a modular
system — and the columns of `D` are linearly independent over `ℚ`, then `C` is symmetric and
its determinant is nonzero.

The linear-algebra input is the identity of kernels
`Matrix.ker_mulVecLin_transpose_mul_self`: over a linear ordered field, `Dᵀ * D` and `D`
have the same kernel, so the Gram matrix is nonsingular exactly when `D` has trivial kernel.

## Main results

* `TauCeti.cartanMatrix_isSymm_of_eq_transpose_mul_decomposition`: a Cartan matrix in Gram
  form is symmetric.
* `TauCeti.cartanMatrix_det_ne_zero_of_eq_transpose_mul_decomposition`: a Cartan matrix in
  Gram form with rationally independent columns has nonzero determinant.

## References

* Ibrahim Assem, Daniel Simson and Andrzej Skowroński, *Elements of the Representation Theory of
  Associative Algebras I*, Chapter III, Section 3.
* Peter Webb, *A Course in Finite Group Representation Theory*, 2016, Theorem 9.5.4 and
  Corollary 9.5.6.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.ObjectProperty
open scoped Matrix

universe u v w

variable {R : Type u} [Ring R] [IsArtinianRing R]
variable {I : Type v} [Fintype I]
variable (P : I → (finiteProjectiveModules R).FullSubcategory)
variable (S : I → FGModuleCat.{u} R) [∀ i, IsSimpleModule R (S i)]
variable (hind : ∀ i, IsIndecomposableModule R (P i).obj)
variable (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[R] ↥(P j).obj))
variable (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
variable (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[R] S j))
variable (hSexhaustive : IsExhaustiveSimpleFamily S)
variable {κ : Type w} [Fintype κ] (D : Matrix κ I ℤ)

/-- **Symmetry from a Gram form.** If the Cartan matrix equals `Dᵀ * D` for an integer matrix
`D`, as Brauer reciprocity asserts for the decomposition matrix, then it is symmetric. -/
theorem cartanMatrix_isSymm_of_eq_transpose_mul_decomposition
    (hC : cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive = D.transpose * D) :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).IsSymm := by
  rw [hC, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The rational image of the Cartan matrix in Gram form is the Gram matrix of the rational
image of `D`. -/
private theorem cartanMatrix_map_cast_of_eq_transpose_mul_decomposition
    (hC : cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive = D.transpose * D) :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).map
        (Int.castRingHom ℚ) =
      (D.map (Int.castRingHom ℚ)).transpose * D.map (Int.castRingHom ℚ) := by
  ext i j
  rw [Matrix.map_apply, hC]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, ← map_mul, ← map_sum]

/-- **Nonvanishing of the Cartan determinant from Brauer reciprocity.** If the Cartan matrix
equals `Dᵀ * D` for an integer matrix `D`, as Brauer reciprocity asserts for the decomposition
matrix of a modular system, and the columns of `D` are linearly independent over `ℚ`, then the
determinant of the Cartan matrix is nonzero. -/
theorem cartanMatrix_det_ne_zero_of_eq_transpose_mul_decomposition [DecidableEq I]
    (hC : cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive = D.transpose * D)
    (hD : ∀ v : I → ℚ, (D.map (Int.castRingHom ℚ)) *ᵥ v = 0 → v = 0) :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det ≠ 0 := by
  intro hdet
  have hdetQ : ((cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso
      hSexhaustive).map (Int.castRingHom ℚ)).det = 0 := by
    rw [show (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).map
          (Int.castRingHom ℚ) =
        (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).map
          (fun x ↦ (x : ℚ)) from rfl,
      ← Int.cast_det, hdet, Int.cast_zero]
  rw [cartanMatrix_map_cast_of_eq_transpose_mul_decomposition P S hind hPnoniso
    hPexhaustive hSnoniso hSexhaustive D hC] at hdetQ
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
  have hvker : v ∈ LinearMap.ker (Matrix.mulVecLin
      ((D.map (Int.castRingHom ℚ)).transpose * D.map (Int.castRingHom ℚ))) := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hv
  rw [Matrix.ker_mulVecLin_transpose_mul_self] at hvker
  have hvD : (D.map (Int.castRingHom ℚ)) *ᵥ v = 0 := by
    have h := hvker
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h
    exact h
  exact hv0 (hD v hvD)

end TauCeti
