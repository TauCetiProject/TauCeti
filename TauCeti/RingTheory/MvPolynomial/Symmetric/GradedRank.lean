/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis.Poincare.Laurent
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous.Dimension
public import TauCeti.RingTheory.MvPolynomial.Symmetric.ArtinBasis.Grading
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous.Dimension

/-!
# The graded rank of polynomials over symmetric polynomials

Give every variable of `R[X₀, …, Xₙ₋₁]` the same integer degree `c`. The Artin monomials
`∏ Xᵢ^(aᵢ)` with `aᵢ < n - i` form a basis over the symmetric polynomials `Λₙ`
(`TauCeti.artinMonomialBasis`), and the Artin monomial of exponent `a` is homogeneous of degree
`c |a|`, where `|a| = ∑ aᵢ`. So the Artin coordinates of a homogeneous polynomial of degree `d`
are symmetric polynomials homogeneous of the complementary degrees `d - c |a|`, and the
polynomials of degree `d` are the direct sum, over the Artin exponents `a`, of the symmetric
polynomials of degree `d - c |a|` (`TauCeti.artinWeightedHomogeneousEquiv`).

The Artin exponents have the same degree generating function as the lengths of permutations,
`∑_a x^|a| = ∑_(w ∈ Sₙ) x^ℓ(w)` (`TauCeti.sum_pow_sum_artinExponent`). Hence, for `c > 0`, the
Laurent-series graded dimension of the polynomial ring is `∑_(w ∈ Sₙ) q^(c ℓ(w))` times that of
`Λₙ`: this factor is the graded rank of polynomials over symmetric polynomials. With variables of
degree two it is `q^(n(n-1)/2) [n]_q!`, where the Laurent quantum factorial `[n]_q!` is the
version of this factor that is invariant under `q ↦ q⁻¹` (for `n = 2`, `1 + q² = q [2]_q`).

The polynomial representation `Polₙ` is free of rank `n!` over `Λₙ`. Its graded rank feeds the
graded dimensions of nilHecke and quiver Hecke algebras.

## Main results

* `TauCeti.artinWeightedHomogeneousEquiv`: the degree-`d` polynomials are the product, over the
  Artin exponents `a`, of the symmetric polynomials of degree `d - c |a|`.
* `TauCeti.gradedDimensionSeries_weightedHomogeneousSubmodule`: the graded dimension of
  polynomials is `∑_(w ∈ Sₙ) q^(c ℓ(w))` times that of symmetric polynomials.
* `TauCeti.gradedDimensionSeries_weightedHomogeneousSubmodule_two`: for variables of degree two
  the factor is `q^(n(n-1)/2) [n]_q!`.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2.
* E. Artin, *Galois Theory*, Notre Dame Mathematical Lectures 2 (1942), §II.G, for the monomial
  basis over symmetric polynomials.
-/

public section

noncomputable section

open MvPolynomial Module Finset LaurentPolynomial

namespace TauCeti

/-! ### The graded rank -/

section GradedRank

variable (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ)

/-- **The graded rank of polynomials over symmetric polynomials.** If every variable has degree
`c > 0`, the graded dimension of the polynomials is `∑_(w ∈ Sₙ) q^(c ℓ(w))` times the graded
dimension of the symmetric polynomials, for any support certificate `h` of the polynomials (for
instance `TauCeti.hasLaurentSeriesSupport_weightedHomogeneousSubmodule_natCast`). -/
theorem gradedDimensionSeries_weightedHomogeneousSubmodule {c : ℤ} (hc : 0 < c)
    (h : HasLaurentSeriesSupport R fun d ↦ weightedHomogeneousSubmodule R (fun _ : Fin n ↦ c) d) :
    gradedDimensionSeries R (fun d ↦ weightedHomogeneousSubmodule R (fun _ : Fin n ↦ c) d) h =
      (∑ w : Equiv.Perm (Fin n),
          HahnSeries.single (c * (permCoxeterSystem n).length w) (1 : ℤ)) *
        gradedDimensionSeries R (fun d ↦ symmetricWeightedHomogeneousSubmodule (Fin n) R c d)
          (hasLaurentSeriesSupport_symmetricWeightedHomogeneousSubmodule R hc) := by
  have hΛ := hasLaurentSeriesSupport_symmetricWeightedHomogeneousSubmodule (σ := Fin n) R hc
  let _ := hΛ.free
  let _ := hΛ.finite
  have hsum : ∑ w : Equiv.Perm (Fin n),
      HahnSeries.single (c * (permCoxeterSystem n).length w) (1 : ℤ) =
        ∑ a : ArtinExponent n, HahnSeries.single (c * ∑ i, (a i : ℕ)) (1 : ℤ) := by
    simpa [HahnSeries.single_pow, mul_comm c] using
      (sum_pow_sum_artinExponent (HahnSeries.single c (1 : ℤ)) n).symm
  rw [hsum]
  ext d
  rw [coeff_gradedDimensionSeries, (artinWeightedHomogeneousEquiv R n c d).finrank_eq,
    Module.finrank_pi_fintype, Nat.cast_sum, Finset.sum_mul, HahnSeries.coeff_sum]
  simp [HahnSeries.coeff_single_mul, -Nat.cast_sum]

/-- **The graded rank for variables of degree two.** The graded dimension of the polynomials is
`q^(n(n-1)/2) [n]_q!` times the graded dimension of the symmetric polynomials. -/
theorem gradedDimensionSeries_weightedHomogeneousSubmodule_two :
    gradedDimensionSeries R (fun d ↦ weightedHomogeneousSubmodule R (fun _ : Fin n ↦ (2 : ℤ)) d)
        (hasLaurentSeriesSupport_weightedHomogeneousSubmodule_natCast (fun _ ↦ 2) fun _ ↦ two_pos) =
      toLaurentSeries (T (n.choose 2 : ℤ) * laurentQuantumFactorial n) *
        gradedDimensionSeries R (fun d ↦ symmetricWeightedHomogeneousSubmodule (Fin n) R 2 d)
          (hasLaurentSeriesSupport_symmetricWeightedHomogeneousSubmodule R two_pos) := by
  rw [gradedDimensionSeries_weightedHomogeneousSubmodule R n two_pos,
    ← sum_T_two_mul_permCoxeterSystem_length, map_sum]
  simp

end GradedRank

end TauCeti
