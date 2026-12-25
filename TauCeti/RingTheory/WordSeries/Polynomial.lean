/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Basic
public import TauCeti.LinearAlgebra.FreeAlgebra

/-!
# Noncommutative polynomials as word series

Polynomials in noncommuting letters `ι` over a commutative semiring `R` are the elements of
Mathlib's free algebra `FreeAlgebra R ι`. This file reads them as word series, through the
`R`-algebra homomorphism `TauCeti.WordSeries.ofFreeAlgebra` that sends each generator to its
letter. The coefficient of a word in the series is the coordinate of the polynomial in the word
basis `FreeAlgebra.basisFreeMonoid`. So the homomorphism is injective, and its range consists of the
series with finitely many nonzero coefficients.

## Main definitions

* `TauCeti.WordSeries.ofFreeAlgebra`: the inclusion of polynomials in word series.

## Main results

* `TauCeti.WordSeries.coeff_ofFreeAlgebra`: the coefficients of a polynomial.
* `TauCeti.WordSeries.ofFreeAlgebra_injective`: a polynomial is determined by its series.
* `TauCeti.WordSeries.mem_range_ofFreeAlgebra_iff`: the polynomials are the series of finite
  support.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Definition 6.5.2(a).
* The inclusion of polynomials and the coefficient formula are adapted from the Axiom
  formalization of Stanley's book, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0):
  `NCPowerSeries.ofMonoidAlgebra` in `EnumerativeCombinatorics/NoncommutativeSeries/Basic.lean` and
  `NCPowerSeries.coeff_ofMonoidAlgebra` in
  `EnumerativeCombinatorics/NoncommutativeSeries/LaurentPolynomialPowers.lean`.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

open FreeAlgebra (basisFreeMonoid)

variable {R ι : Type*} [CommSemiring R]

variable (R ι) in
/-- The inclusion of noncommutative polynomials in word series: the `R`-algebra homomorphism that
sends each generator to its letter. -/
def ofFreeAlgebra : FreeAlgebra R ι →ₐ[R] WordSeries ι R :=
  FreeAlgebra.lift R X

@[simp] theorem ofFreeAlgebra_ι (i : ι) : ofFreeAlgebra R ι (FreeAlgebra.ι R i) = X i :=
  FreeAlgebra.lift_ι_apply _ _

/-- The basis vector of a word in the free algebra is sent to the series of that word. -/
theorem ofFreeAlgebra_basisFreeMonoid (w : FreeMonoid ι) :
    ofFreeAlgebra R ι (basisFreeMonoid R ι w) = monomial w 1 := by
  simp [map_list_prod, Function.comp_def, list_prod_X]

/-- The coefficients of a polynomial are its coordinates in the word basis. -/
@[simp] theorem coeff_ofFreeAlgebra (p : FreeAlgebra R ι) (w : FreeMonoid ι) :
    coeff w (ofFreeAlgebra R ι p) = (basisFreeMonoid R ι).repr p w := by
  classical
  refine ((basisFreeMonoid R ι).repr_apply_eq (fun p w => coeff w (ofFreeAlgebra R ι p))
    (fun p q => ?_) (fun r p => ?_) (fun v => ?_) p w).symm
  · ext w
    simp
  · ext w
    simp
  · ext w
    simp [ofFreeAlgebra_basisFreeMonoid, Finsupp.single_apply, eq_comm, -basisFreeMonoid_apply]

/-- A polynomial is determined by its series. -/
theorem ofFreeAlgebra_injective : Function.Injective (ofFreeAlgebra R ι) := fun p q h =>
  (basisFreeMonoid R ι).ext_elem fun w => by
    rw [← coeff_ofFreeAlgebra, h, coeff_ofFreeAlgebra]

/-- The polynomials are the word series with finitely many nonzero coefficients. -/
theorem mem_range_ofFreeAlgebra_iff {f : WordSeries ι R} :
    f ∈ (ofFreeAlgebra R ι).range ↔ (Function.support fun w => coeff w f).Finite := by
  refine ⟨?_, fun hf => ⟨(basisFreeMonoid R ι).repr.symm (.ofSupportFinite _ hf), ?_⟩⟩
  · rintro ⟨p, rfl⟩
    simp
  · ext w
    simp [Finsupp.ofSupportFinite_coe]

end TauCeti.WordSeries
