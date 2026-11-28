/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.Algebra.Squarefree.Basic
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap

/-!
# Quotient lengths and squarefreeness in discrete valuation rings

The length of `R/I` for a nonzero ideal of a discrete valuation ring is the exponent of its
maximal ideal in `I`. This is the local length calculation used for different ideals.

An element is squarefree exactly when the length of the quotient by its principal
ideal (`Ring.ord`) is at most one. This detects reducedness of principal divisors at
codimension-one points.

For the fraction field `K` of a discrete valuation ring `A`, `K ⧸ A` satisfies the length-one
cogenerator condition `TauCeti.length_linearMap_quotient_eq_one_of_isMaximal`:
`Module.length A ((A ⧸ 𝔪) →ₗ[A] (K ⧸ A)) = 1` for every maximal ideal `𝔪` of `A`.
-/

public section

namespace Ideal

open IsLocalRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The length of the quotient by a nonzero ideal of a discrete valuation ring is its
multiplicity at the maximal ideal. -/
theorem length_quotient_eq_multiplicity (I : Ideal R) (hI : I ≠ ⊥) :
    Module.length R (R ⧸ I) = multiplicity (maximalIdeal R) I := by
  have hgen : Submodule.IsPrincipal.generator I ≠ 0 := by
    intro hzero
    apply hI
    rw [← span_singleton_generator I, hzero, span_singleton_zero]
  rw [← span_singleton_generator I, ← Ring.ord]
  exact (Ring.ord_eq_addVal _).trans
    (TauCeti.IsDiscreteValuationRing.addVal_eq_multiplicity_span_singleton hgen)

end Ideal

namespace TauCeti.Ring

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- In a discrete valuation ring an element is squarefree exactly when the quotient by
its principal ideal has length at most one. -/
theorem squarefree_iff_ord_le_one {f : R} :
    Squarefree f ↔ Ring.ord R f ≤ 1 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [Ring.ord_eq_addVal]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hf hπ
  rw [Ring.ord_eq_addVal, IsDiscreteValuationRing.addVal_def' u hπ n]
  constructor
  · intro h
    obtain h | h := h.of_mul_right.eq_zero_or_one_of_pow_of_not_isUnit hπ.not_isUnit <;>
      simp [h]
  · intro hn
    have hn : n ≤ 1 := by exact_mod_cast hn
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · simp
    · simpa using (associated_unit_mul_left π u u.isUnit).squarefree_iff.mpr hπ.squarefree

end TauCeti.Ring

namespace TauCeti

/-- **Cogenerator condition for `K ⧸ A`**: for a discrete valuation ring `A` with fraction field `K`
and any maximal ideal `𝔪` of `A`, `Hom_A(A ⧸ 𝔪, K ⧸ A)` has length `1`. -/
theorem length_linearMap_quotient_eq_one_of_isMaximal (A K : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    (𝔪 : Ideal A) (h𝔪 : 𝔪.IsMaximal) :
    Module.length A ((A ⧸ 𝔪) →ₗ[A] (K ⧸ (1 : Submodule A K))) = 1 := by
  obtain rfl := IsLocalRing.eq_maximalIdeal h𝔪
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hpow : (IsLocalRing.maximalIdeal A ^ 1 : Ideal A) = IsLocalRing.maximalIdeal A := pow_one _
  have e : ((A ⧸ IsLocalRing.maximalIdeal A) →ₗ[A] (K ⧸ (1 : Submodule A K))) ≃ₗ[A]
      (A ⧸ IsLocalRing.maximalIdeal A) :=
    ((IsLocalRing.maximalIdeal A).quotientLinearMapEquivTorsionBySet _).trans
      ((LinearEquiv.ofEq _ _ (by rw [hpow])).symm.trans
        ((quotientMaximalIdealPowEquivTorsionBySet K hϖ 1).symm.trans
          (Submodule.quotEquivOfEq _ _ hpow)))
  rw [e.length_eq, Module.length_eq_one_iff]
  exact isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal A).out

end TauCeti
