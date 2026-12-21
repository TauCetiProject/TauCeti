/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Localization of the extended Rees algebra

Inverting the deformation parameter `t⁻¹` of the extended Rees algebra
`R[It,t⁻¹]` gives the Laurent polynomial ring `R[t,t⁻¹]`.
Geometrically, this identifies the complement of the special fibre of the affine
deformation to the normal cone with the trivial family over the multiplicative group.

## Source

Adapted from `isLocalization_parameter` in Paul-Lez/GromovWitten,
[Cones/DeformationSpace.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Cones/DeformationSpace.lean) (Apache-2.0).
-/

public section

open LaurentPolynomial

namespace Ideal.extendedReesAlgebra

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- Inverting the parameter of the extended Rees algebra recovers the entire Laurent
polynomial ring. -/
instance isLocalizationAway_tInv : IsLocalization.Away (tInv I) R[T;T⁻¹] := by
  refine IsLocalization.Away.mk (tInv I) ?_ (fun f ↦ ?_) (fun x y h ↦ ?_)
  · simpa only [Subalgebra.algebraMap_def, Algebra.algebraMap_self_apply, coe_tInv] using
      (isUnit_T (R := R) (-1))
  · let n := (trunc f).natDegree + 1
    let g := f * T (-(n : ℤ))
    have hg : g ∈ I.extendedReesAlgebra := by
      apply Ideal.mem_extendedReesAlgebra_iff_forall_natCast.mpr
      intro m
      dsimp only [g]
      rw [coeff_mul_T, sub_neg_eq_add, ← Nat.cast_add, ← coeff_trunc]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [n]; omega)]
      exact zero_mem _
    refine ⟨n, ⟨g, hg⟩, ?_⟩
    simp only [Subalgebra.algebraMap_def, Algebra.algebraMap_self_apply, coe_tInv,
      g, T_pow]
    congr 2
    simp
  · rw [Subalgebra.algebraMap_def, Subalgebra.algebraMap_def,
      Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply] at h
    exact ⟨0, by simpa using Subtype.ext h⟩

end Ideal.extendedReesAlgebra
