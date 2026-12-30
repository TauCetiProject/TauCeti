/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.InverseCartier
import TauCeti.RingTheory.Kaehler.DeRham.Cartier.Basis
import TauCeti.RingTheory.Kaehler.PBasis

/-!
# The Cartier isomorphism for fields

Let `k` be a field of characteristic `p`, over a base ring `R` whose image in `k` consists of `p`-th
powers, for instance `ℤ` or a perfect field. This file proves that the inverse Cartier operator

`C⁻¹ : ⋀_k Ω[k⁄R] → H(⋀_k Ω[k⁄R])`, `a ↦ [a ^ p]`, `db ↦ [b ^ (p - 1) db]`

is bijective. The degree `[k : k ^ p]` may be infinite. The condition on the base ring is necessary:
in degree zero, the theorem says that every element of `k` with zero differential is a `p`-th power.
It is the case of a `p`-basis of `k` in `TauCeti.KaehlerDeRham.bijective_inverseCartier_of_basis`.

## Main results

* `TauCeti.KaehlerDeRham.bijective_inverseCartier_of_mem_fieldRange`: the Cartier isomorphism for a
  field.

## References

* P. Cartier, *Une nouvelle opération sur les formes différentielles*, C. R. Acad. Sci. Paris
  **244** (1957), 426–428.
* N. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  Theorem 7.2.
* S. Bloch and K. Kato, *p-adic étale cohomology*, Publ. Math. IHÉS **63** (1986), §2.
-/

public section

open KaehlerDifferential

namespace TauCeti.KaehlerDeRham

variable {R : Type*} [CommRing R]

/-- **The Cartier isomorphism for a field.** Let `k` be a field of characteristic `p`, and let `R`
be a ring mapping to `k` with image in `k ^ p`, for instance `ℤ` or a perfect field. Then the
inverse Cartier operator `⋀_k Ω[k⁄R] → H(⋀_k Ω[k⁄R])` is bijective. -/
theorem bijective_inverseCartier_of_mem_fieldRange (p : ℕ) [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [Algebra R k] (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) :
    Function.Bijective (inverseCartier p R k) := by
  obtain ⟨t, B, b, hB⟩ := KaehlerDifferential.exists_basis_D R k
  refine bijective_inverseCartier_of_basis p hB (fun i ↦ isUnit_iff_ne_zero.mpr fun h ↦ ?_)
    fun x hx ↦ (D_eq_zero_iff_mem_fieldRange_frobenius hR x).mp hx
  exact B.ne_zero i (by rw [← hB, h, map_zero])

end TauCeti.KaehlerDeRham
