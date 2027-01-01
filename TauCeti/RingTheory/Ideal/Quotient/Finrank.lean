/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# The dimension of the image of a subspace modulo an ideal

Let `A` be an algebra over a commutative ring `K`, `I` a two-sided ideal of `A` and `F` a
`K`-submodule of `A`. The image of `F` in `A ⧸ I` is `F ⧸ (F ∩ I)`, so it is isomorphic to the range
of every linear map on `F` whose kernel is `F ∩ I`. For a linear map recording conditions on the
elements of `F`, such as values of polynomials at points, this computes its rank in terms of the
ideal of the elements satisfying the conditions.

If `K` is a field, or more generally satisfies rank–nullity, dimensions can be counted: the
dimensions of the image of `F` in `A ⧸ I` and of `F ∩ I` add up to that of `F`, and for `I ≤ J` the
image of `F` in `A ⧸ J` is smaller than the image in `A ⧸ I` by the dimension of the part of the
latter that vanishes in `A ⧸ J`.

## Main results

* `Ideal.finrank_range_eq_finrank_map_mk`: a linear map on `F` with kernel `F ∩ I` has rank the
  dimension of the image of `F` in `A ⧸ I`.
* `Ideal.finrank_map_mk_add_finrank_inf`: rank–nullity for the image of `F` in `A ⧸ I`.
* `Ideal.finrank_map_mk_add_finrank_inf_ker_factorₐ`: rank–nullity for the quotient map
  `A ⧸ I → A ⧸ J` on the image of `F` in `A ⧸ I`.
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

section RankNullity

universe v

variable {K : Type*} {A : Type v} [CommRing K] [HasRankNullity.{v} K] [Ring A] [Algebra K A]

/-- **Rank–nullity modulo an ideal.** For a finite submodule `F` of an algebra `A` and a two-sided
ideal `I`, the dimension of the image of `F` in `A ⧸ I` plus the dimension of the space of elements
of `F` lying in `I` is the dimension of `F`. -/
theorem finrank_map_mk_add_finrank_inf (I : Ideal A) [I.IsTwoSided] (F : Submodule K A)
    [Module.Finite K F] :
    finrank K (F.map (Ideal.Quotient.mkₐ K I).toLinearMap) +
      finrank K ↥(F ⊓ I.restrictScalars K) = finrank K F := by
  have hker : LinearMap.ker (Ideal.Quotient.mkₐ K I).toLinearMap = I.restrictScalars K := by
    ext p
    simp [Ideal.Quotient.eq_zero_iff_mem]
  rw [← hker]
  exact LinearMap.finrank_map_add_finrank_inf_ker _ _

/-- **Rank–nullity for a quotient of quotients.** Let `I ≤ J` be two-sided ideals of an algebra `A`
and `F` a submodule of `A` whose image in `A ⧸ I` is finite. The dimension of the image of `F` in
`A ⧸ J` plus the dimension of the space of elements of the image of `F` in `A ⧸ I` that vanish in
`A ⧸ J` is the dimension of the image of `F` in `A ⧸ I`. -/
theorem finrank_map_mk_add_finrank_inf_ker_factorₐ {I J : Ideal A} [I.IsTwoSided] [J.IsTwoSided]
    (hIJ : I ≤ J) (F : Submodule K A)
    [Module.Finite K (F.map (Ideal.Quotient.mkₐ K I).toLinearMap)] :
    finrank K (F.map (Ideal.Quotient.mkₐ K J).toLinearMap) +
        finrank K ↥(F.map (Ideal.Quotient.mkₐ K I).toLinearMap ⊓
          LinearMap.ker (Ideal.Quotient.factorₐ K hIJ).toLinearMap) =
      finrank K (F.map (Ideal.Quotient.mkₐ K I).toLinearMap) := by
  rw [← Ideal.Quotient.factorₐ_comp_mk K hIJ, AlgHom.comp_toLinearMap, Submodule.map_comp]
  exact LinearMap.finrank_map_add_finrank_inf_ker _ _

end RankNullity

end Ideal
