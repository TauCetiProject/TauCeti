/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Coinvariant.Blocks
public import TauCeti.RingTheory.MvPolynomial.Demazure.Coinvariant
public import TauCeti.LinearAlgebra.BilinearForm.TensorProduct

/-!
# Poincaré transpose of coinvariant block splitting

The tensor Poincaré pairing is perfect, and transposing the surjective block-splitting map
under the Poincaré pairings gives an injective map back to the larger coinvariant algebra.
The construction works over every commutative ring.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2 and Proposition 3.11, for the parabolic restriction motivating this transpose.
-/

public section

noncomputable section

namespace TauCeti.PolynomialCoinvariant

open scoped TensorProduct

variable {R : Type*} [CommRing R] {n m : ℕ}

local notation "P" l => LinearMap.compr₂
  (LinearMap.mul R (PolynomialCoinvariant R (Fin l)))
  (PolynomialCoinvariant.longestDemazure R l)

variable (R n m) in
/-- The tensor product of the Poincaré pairings on the two coinvariant algebras. -/
def outerCoinvariantPairing : LinearMap.BilinForm R
    (PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m)) :=
  LinearMap.BilinForm.tmul (P n) (P m)

/-- On pure tensors the pairing is the product of the two integrals. -/
@[simp]
theorem outerCoinvariantPairing_tmul (p p' : PolynomialCoinvariant R (Fin n))
    (q q' : PolynomialCoinvariant R (Fin m)) :
    outerCoinvariantPairing R n m (p ⊗ₜ q) (p' ⊗ₜ q') =
      PolynomialCoinvariant.longestDemazure R m (q * q') *
        PolynomialCoinvariant.longestDemazure R n (p * p') := by
  simp [outerCoinvariantPairing, LinearMap.BilinForm.tmul, smul_eq_mul]

/-- The tensor Poincaré pairing is perfect over every commutative ring. -/
instance isPerfPair_outerCoinvariantPairing : (outerCoinvariantPairing R n m).IsPerfPair := by
  simpa only [outerCoinvariantPairing] using
    (LinearMap.BilinForm.isPerfPair_tmul (P n) (P m))

variable (R n m) in
/-- The transpose of the splitting map with respect to the Poincaré pairings. -/
def splitBlocksTranspose :
    (PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m)) →ₗ[R]
      PolynomialCoinvariant R (Fin (n + m)) :=
  (P (n + m)).toPerfPair.symm.toLinearMap ∘ₗ
    (splitBlocks R n m).toLinearMap.dualMap ∘ₗ outerCoinvariantPairing R n m

/-- The transpose is characterized by integration against arbitrary coinvariant classes. -/
theorem longestDemazure_splitBlocksTranspose_mul
    (u : PolynomialCoinvariant R (Fin n) ⊗[R] PolynomialCoinvariant R (Fin m))
    (q : PolynomialCoinvariant R (Fin (n + m))) :
    PolynomialCoinvariant.longestDemazure R (n + m) (splitBlocksTranspose R n m u * q) =
      outerCoinvariantPairing R n m u (splitBlocks R n m q) := by
  exact LinearMap.congr_fun ((P (n + m)).apply_symm_toPerfPair_self
    ((splitBlocks R n m).toLinearMap.dualMap (outerCoinvariantPairing R n m u))) q

/-- The transpose of the surjective splitting map is injective. -/
theorem splitBlocksTranspose_injective : Function.Injective (splitBlocksTranspose R n m) :=
  (P (n + m)).toPerfPair.symm.injective.comp
    ((LinearMap.dualMap_injective_of_surjective splitBlocks_surjective).comp
      (LinearMap.IsPerfPair.bijective_left (outerCoinvariantPairing R n m)).injective)

end TauCeti.PolynomialCoinvariant
