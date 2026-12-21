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

Adapted from GromovWitten, `AlgebraicGeometry/Cones/DeformationSpace.lean`.
-/

public section

open LaurentPolynomial

namespace Ideal.extendedReesAlgebra

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- Inverting the parameter of the extended Rees algebra recovers the entire Laurent
polynomial ring. -/
theorem isLocalizationAway_tInv : IsLocalization.Away (tInv I) R[T;T⁻¹] where
  map_units := by
    rintro ⟨t, ht⟩
    obtain ⟨n, rfl⟩ := ht
    change IsUnit ((tInv I ^ n : I.extendedReesAlgebra) : R[T;T⁻¹])
    rw [Subalgebra.coe_pow, coe_tInv, T_pow]
    exact isUnit_T _
  surj := by
    intro f
    let n := (trunc f).natDegree + 1
    let g := f * T (-(n : ℤ))
    have hg : g ∈ I.extendedReesAlgebra := by
      apply Ideal.mem_extendedReesAlgebra_iff_forall_natCast.mpr
      intro m
      change (f * T (-(n : ℤ))).coeff m ∈ I ^ m
      rw [coeff_mul_T, sub_neg_eq_add, ← Nat.cast_add, ← coeff_trunc]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [n]; omega)]
      exact zero_mem _
    refine ⟨(⟨g, hg⟩, ⟨tInv I ^ n, n, rfl⟩), ?_⟩
    change f * ((tInv I ^ n : I.extendedReesAlgebra) : R[T;T⁻¹]) = g
    rw [Subalgebra.coe_pow, coe_tInv, T_pow]
    congr 2
    simp
  exists_of_eq := by
    intro x y h
    exact ⟨1, by rw [Subtype.ext (h : (x : R[T;T⁻¹]) = y)]⟩

end Ideal.extendedReesAlgebra
