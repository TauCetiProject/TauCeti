/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Coinvariant
public import TauCeti.RepresentationTheory.SymmetricAlgebra.HilbertIdeal
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Permutation

/-!
# Polynomial coordinates for the symmetric coinvariant ideal

The symmetric augmentation ideal in finitely many polynomial variables is the Hilbert ideal
of the dual permutation representation, transported along `SymmetricAlgebra.equivMvPolynomial`.
This identifies the defining ideal of `TauCeti.PolynomialCoinvariant` with the
representation-theoretic construction: symmetric polynomials vanish modulo their constant
coefficients.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial

variable {R σ : Type*} [CommRing R]

/-- In finitely many variables, the symmetric augmentation ideal is the Hilbert ideal of the
dual permutation representation, expressed in polynomial coordinates. -/
theorem symmetricAugmentationIdeal_eq_map_symmetricAlgebraHilbertIdeal [Finite σ]
    [DecidableEq σ] :
    symmetricAugmentationIdeal R σ =
      Ideal.map (SymmetricAlgebra.equivMvPolynomial (MonoidAlgebra.basis σ R).dualBasis)
        (Representation.ofMulAction R (Equiv.Perm σ) σ).dual.symmetricAlgebraHilbertIdeal := by
  let e := SymmetricAlgebra.equivMvPolynomial (MonoidAlgebra.basis σ R).dualBasis
  have hconst (p : MvPolynomial σ R) :
      SymmetricAlgebra.algebraMapInv (e.symm p) = constantCoeff p := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [constantCoeff_C, ← algebraMap_eq, e.symm.commutes,
        SymmetricAlgebra.algebraMapInv.commutes]
      rfl
    | add p q hp hq => simp [hp, hq]
    | mul_X p i _ => simp [map_mul, e, SymmetricAlgebra.equivMvPolynomial_symm_X,
        SymmetricAlgebra.algebraMapInv_ι]
  apply le_antisymm
  · apply symmetricAugmentationIdeal_le_iff.mpr
    intro p hp hzero
    have hmem := (Representation.ofMulAction R (Equiv.Perm σ) σ).dual
      |>.mem_symmetricAlgebraHilbertIdeal_of_mem
        ((Representation.mem_symmetricAlgebraInvariants_ofMulAction_perm_dual_iff R σ _).mpr
          (by simpa only [e, AlgEquiv.apply_symm_apply] using hp))
        (TauCeti.SymmetricAlgebra.mem_irrelevant_iff_algebraMapInv_eq_zero.mpr
          ((hconst p).trans hzero))
    simpa only [e, AlgEquiv.apply_symm_apply] using Ideal.mem_map_of_mem e hmem
  · rw [Ideal.map_le_iff_le_comap, Representation.symmetricAlgebraHilbertIdeal_le_iff]
    intro p hp hzero
    have hsym : (e p).IsSymmetric :=
      (Representation.mem_symmetricAlgebraInvariants_ofMulAction_perm_dual_iff R σ _).mp hp
    have hc : constantCoeff (e p) = 0 := by
      rw [← hconst, AlgEquiv.symm_apply_apply]
      exact TauCeti.SymmetricAlgebra.mem_irrelevant_iff_algebraMapInv_eq_zero.mp hzero
    simpa only [Ideal.mem_comap, hc, map_zero, sub_zero] using hsym.sub_C_constantCoeff_mem

end TauCeti
