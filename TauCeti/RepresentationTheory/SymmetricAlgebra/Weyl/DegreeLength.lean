/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Poincare
public import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Basic
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Weyl.CoinvariantBasis
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.Module.GradedModule.Basis
import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Degrees
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# The degrees of a Weyl group and its length polynomial

Let `P` be a finite reduced crystallographic root pairing over a field `K` of characteristic zero,
with base `b` and Weyl group `W` acting on the finite-dimensional weight space `M`, and let `ℓ` be
the length function of the Coxeter system of `b`. Write `C = Sym(M*) ⧸ I` for the coinvariant
algebra, graded by the images `Cⱼ` of the homogeneous polynomial functions of degree `j`.

This file proves that `dim Cⱼ = #{w ∈ W | ℓ(w) = j}`, so that the Hilbert series of `C` is the
length-generating polynomial `∑_w t^ℓ(w)`, and then that this polynomial is
`∏ᵢ (1 + t + ⋯ + t^(dᵢ - 1))` for the degrees `dᵢ` of any system of basic invariants of `W`:
the degrees of a Weyl group determine the distribution of lengths in it.

## Method

The Bernstein–Gelfand–Gelfand basis `RootPairing.Base.coinvariantBasis` of `C` is homogeneous,
its member at `w` lying in degree `ℓ(w w₀)`, so the vectors of degree `j` form a basis of `Cⱼ`,
and `w ↦ w w₀` matches them with the elements of length `j`. On the other hand, the Hilbert
series of `C` times `(1 - t)^(dim M)` is `∏ᵢ (1 - t^dᵢ)`, there are `dim M` basic invariants, and
`1 - t^d = (1 - t)(1 + t + ⋯ + t^(d - 1))`; cancelling `(1 - t)^(dim M)` gives the product
formula.

## Main results

* `RootPairing.Base.finrank_quotientPiece_symmetricAlgebraHilbertIdeal_eq_natCard`: the
  degree-`j` piece of the coinvariant algebra has dimension `#{w | ℓ(w) = j}`.
* `RootPairing.Base.mk_finrank_quotientPiece_symmetricAlgebraHilbertIdeal_eq_poincarePolynomial`:
  the Hilbert series of the coinvariant algebra is the Poincaré polynomial of the Weyl group.
* `RootPairing.poincarePolynomial_weylCoxeterSystem_eq_prod`: the Poincaré polynomial
  `∑_w t^ℓ(w)` is `∏ᵢ (1 + t + ⋯ + t^(dᵢ - 1))`.

## References

* I. G. Macdonald, *The Poincaré series of a Coxeter group*, Math. Ann. **199** (1972), 161–174,
  (2.6), p. 164.
* L. Solomon, *The orders of the finite Chevalley groups*, J. Algebra **3** (1966), 376–393.
* I. N. Bernstein, I. M. Gelfand, S. I. Gelfand, *Schubert cells and cohomology of the spaces
  G/P*, Russian Math. Surveys 28 (1973), 1–26.
* H. Hiller, *Geometry of Coxeter Groups*, Research Notes in Mathematics 54, Pitman, 1982,
  Chapter IV.
-/

public section

open Module Polynomial TauCeti TauCeti.SymmetricAlgebra TauCeti.GradedAlgebra

namespace RootPairing

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [FiniteDimensional K M] [Finite ι]

section Base

variable {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- **The graded dimensions of the Weyl coinvariant algebra count lengths**: the image of the
polynomial functions of degree `j` in the coinvariant algebra has dimension the number of
elements of the Weyl group of length `j`. -/
theorem Base.finrank_quotientPiece_symmetricAlgebraHilbertIdeal_eq_natCard (j : ℕ) :
    finrank K (quotientPiece (homogeneousSubmodule K (Dual K M))
        P.weylGroupRootRep.dual.symmetricAlgebraHilbertIdeal j) =
      Nat.card {w : P.weylGroup // (weylCoxeterSystem P b).length w = j} := by
  classical
  let := gradedAlgebraQuotientPiece (homogeneousSubmodule K (Dual K M)) _
    P.weylGroupRootRep.dual.isHomogeneous_symmetricAlgebraHilbertIdeal
  have hb (w : P.weylGroup) : b.coinvariantBasis w ∈
      quotientPiece (homogeneousSubmodule K (Dual K M))
        P.weylGroupRootRep.dual.symmetricAlgebraHilbertIdeal
        ((weylCoxeterSystem P b).length (w * longestElement P b)) := by
    rw [b.coinvariantBasis_apply]
    exact mk_mem_quotientPiece _ _
      (b.dividedDifference_prod_posRootsFinset_mem_homogeneousSubmodule w)
  rw [finrank_eq_nat_card_basis (b.coinvariantBasis.decompositionPiece _ _ hb j)]
  exact Nat.card_congr ((Equiv.mulRight (longestElement P b)).subtypeEquiv fun _ ↦ Iff.rfl)

/-- **The Hilbert series of the Weyl coinvariant algebra is the length polynomial**:
`∑ⱼ dim Cⱼ tʲ = ∑_w t^ℓ(w)`, the Poincaré polynomial of the Coxeter system of `b`. -/
theorem Base.mk_finrank_quotientPiece_symmetricAlgebraHilbertIdeal_eq_poincarePolynomial :
    letI := P.finite_weylGroup_of_base b
    PowerSeries.mk (fun j ↦ (finrank K (quotientPiece (homogeneousSubmodule K (Dual K M))
        P.weylGroupRootRep.dual.symmetricAlgebraHilbertIdeal j) : ℤ)) =
      (poincarePolynomial (weylCoxeterSystem P b) : PowerSeries ℤ) := by
  ext j
  rw [PowerSeries.coeff_mk, coeff_coe, coeff_poincarePolynomial,
    b.finrank_quotientPiece_symmetricAlgebraHilbertIdeal_eq_natCard]

end Base

/-- **The length polynomial of a Weyl group is the product of the degree polynomials**
(Chevalley, Solomon). For a finite reduced crystallographic root pairing over a field of
characteristic zero, with base `b`, the length-generating polynomial `∑_w t^ℓ(w)` of the Weyl
group is `∏ᵢ (1 + t + ⋯ + t^(dᵢ - 1))`, for the degrees `dᵢ` of any system of basic invariants
of the Weyl group acting on the weight space. -/
theorem poincarePolynomial_weylCoxeterSystem_eq_prod (P : RootPairing ι K M N)
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {κ : Type*} [Fintype κ]
    {f : κ → P.weylGroupRootRep.dual.symmetricAlgebraInvariants} {d : κ → ℕ}
    (hf : P.weylGroupRootRep.dual.IsBasicInvariants f d) :
    letI := P.finite_weylGroup_of_base b
    poincarePolynomial (weylCoxeterSystem P b) =
      ∏ k, ∑ i ∈ Finset.range (d k), (X : ℤ[X]) ^ i := by
  have := P.finite_weylGroup_of_base b
  have h := P.mk_finrank_quotientPiece_hilbertIdeal_weylGroupRootRep_dual_mul_one_sub_X_pow
    (S := ℤ) (Nat.cast_ne_zero.2 Nat.card_pos.ne') f d hf.homogeneous hf.bijective_aeval
  rw [b.mk_finrank_quotientPiece_symmetricAlgebraHilbertIdeal_eq_poincarePolynomial] at h
  have hcard : Fintype.card κ = finrank K M := by
    rw [← Nat.card_eq_fintype_card]
    exact hf.natCard_eq_finrank_of_dual
  -- `∏ᵢ (1 - t^dᵢ) = (1 - t)^(dim M) ∏ᵢ (1 + ⋯ + t^(dᵢ - 1))`, as there are `dim M` factors
  have hgeom : ∏ k, (1 - X ^ d k : ℤ[X]) =
      (1 - X) ^ finrank K M * ∏ k, ∑ i ∈ Finset.range (d k), (X : ℤ[X]) ^ i := by
    rw [← hcard, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    simp only [mul_neg_geom_sum]
  have hX : (1 - X : ℤ[X]) ^ finrank K M ≠ 0 :=
    pow_ne_zero _ fun h0 ↦ X_sub_C_ne_zero (1 : ℤ) (by rw [map_one, ← neg_sub, h0, neg_zero])
  refine mul_left_cancel₀ hX ?_
  rw [← hgeom, mul_comm]
  apply coe_injective
  rw [coe_mul, coe_pow, coe_sub, coe_one, coe_X, h,
    ← coeToPowerSeries.ringHom_apply (φ := ∏ k, _), map_prod]
  simp only [coeToPowerSeries.ringHom_apply, coe_sub, coe_one, coe_pow, coe_X]

end RootPairing
