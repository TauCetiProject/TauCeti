/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Algebra.CharP.Algebra
import TauCeti.RingTheory.Kaehler.PBasis

/-!
# Functions with zero differential are `p`-th powers

Let `R` be a perfect ring of prime characteristic `p` and `A` an integrally closed domain over `R`.
The functions `x : A` with `d x = 0` in `Ω[A⁄R]` are the `p`-th powers of elements of `A`. For a
field `A` this is `TauCeti.D_eq_zero_iff_mem_fieldRange_frobenius`; in general a `p`-th root exists
in the fraction field, and it is integral over `A`.

## Main declarations

* `TauCeti.exists_pow_eq_iff_D_eq_zero`: `x` is a `p`-th power if and only if `d x = 0`.

## References

* The Stacks Project, Tag 07P2.
-/

public section

open KaehlerDifferential

namespace TauCeti

/-- **The kernel of the universal derivation of a normal domain in characteristic `p`.** Over a
perfect ring `R` of prime characteristic `p`, an element of an integrally closed domain `A` is a
`p`-th power in `A` if and only if its differential in `Ω[A⁄R]` is zero. -/
theorem exists_pow_eq_iff_D_eq_zero (p : ℕ) [Fact p.Prime] {R A : Type*} [CommRing R] [CharP R p]
    [PerfectRing R p] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra R A] [CharP A p]
    {x : A} : (∃ z : A, z ^ p = x) ↔ D R A x = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, CharP.cast_eq_zero, zero_smul]
  · intro hx
    let F := FractionRing A
    have : CharP F p := charP_of_injective_algebraMap (IsFractionRing.injective A F) p
    have hR (r : R) : algebraMap R F r ∈ (frobenius F p).fieldRange := by
      obtain ⟨s, rfl⟩ := surjective_frobenius R p r
      exact ⟨algebraMap R F s, by simp [frobenius_def]⟩
    have hxF : D R F (algebraMap A F x) = 0 := by
      rw [← KaehlerDifferential.map_D R R A F, hx, map_zero]
    obtain ⟨z, hz⟩ := (D_eq_zero_iff_mem_fieldRange_frobenius hR _).mp hxF
    rw [frobenius_def] at hz
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := A)
      (Fact.out : p.Prime).pos (hz ▸ isIntegral_algebraMap : IsIntegral A (z ^ p))
    exact ⟨w, IsFractionRing.injective A F (by rw [map_pow, hz])⟩

end TauCeti
