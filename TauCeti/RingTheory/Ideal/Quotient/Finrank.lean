/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The dimension of the image of a subspace modulo an ideal

Let `A` be an algebra over a commutative ring `K`, `I` a two-sided ideal of `A` and `F` a
`K`-submodule of `A`. The image of `F` in `A ⧸ I` is `F ⧸ (F ∩ I)`, so it is isomorphic to the range
of every linear map on `F` whose kernel is `F ∩ I`. For a linear map recording conditions on the
elements of `F`, such as values of polynomials at points, this computes its rank in terms of the
ideal of the elements satisfying the conditions.

## Main results

* `Ideal.finrank_range_eq_finrank_map_mk`: a linear map on `F` with kernel `F ∩ I` has rank the
  dimension of the image of `F` in `A ⧸ I`.
-/

public section

namespace Ideal

open Module

/-- If the kernel of a linear map `g` on a submodule `F` of an algebra `A` consists of the elements
of `F` in a two-sided ideal `I`, then the rank of `g` is the dimension of the image of `F` in
`A ⧸ I`. -/
theorem finrank_range_eq_finrank_map_mk {K A M : Type*} [CommRing K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module K M] (I : Ideal A) [I.IsTwoSided] {F : Submodule K A}
    (g : F →ₗ[K] M) (hg : ∀ x, g x = 0 ↔ (x : A) ∈ I) :
    finrank K (LinearMap.range g) =
      finrank K (F.map (Ideal.Quotient.mkₐ K I).toLinearMap) := by
  have hker : LinearMap.ker g =
      LinearMap.ker ((Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict F) := by
    ext x
    simp [hg, Ideal.Quotient.eq_zero_iff_mem]
  rw [← LinearMap.range_domRestrict, ← g.quotKerEquivRange.finrank_eq, hker,
    (LinearMap.quotKerEquivRange _).finrank_eq]

end Ideal
