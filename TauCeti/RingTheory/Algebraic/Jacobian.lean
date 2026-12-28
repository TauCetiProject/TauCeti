/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
import TauCeti.RingTheory.Etale.JacobianOpen
import TauCeti.RingTheory.QuasiFinite.Basic

/-!
# The Jacobian criterion for algebraic elements over an integral domain

Let `p` be a system of `n` polynomials in `n` variables over an integral domain `R`, and let `x` be
a common zero of them in a commutative `R`-algebra `A`. If the Jacobian determinant of `p` at `x` is
not a zero divisor in `A`, then every coordinate of `x` is algebraic over `R`
(`TauCeti.isAlgebraic_of_aeval_jacobian_mem_nonZeroDivisors`). In particular this holds when the
determinant is a unit, or when it is nonzero and `A` is a domain. Over a field the coordinates are
moreover separable when the determinant is a unit
(`TauCeti.isSeparable_of_isUnit_aeval_jacobian`). The version over a domain applies to equations
whose coefficients are themselves polynomials, such as those of algebraic power series, without
passing to fields of fractions first.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Lemma 6.6.9, for field extensions.
* The case of field extensions is also `isAlgebraic_of_aeval_eq_zero_of_det_ne_zero` in
  `EnumerativeCombinatorics/NoncommutativeSeries/Jacobian.lean` of the Axiom formalization of
  Stanley's book, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0). The proof here instead
  follows that of `TauCeti.isSeparable_of_isUnit_aeval_jacobian`.
-/

public section

namespace TauCeti

open MvPolynomial

/-- **The Jacobian criterion over an integral domain.** Let `p` be a square system of polynomials
over an integral domain `R` and `x` a point of a commutative `R`-algebra `A` at which every `p i`
vanishes and the Jacobian determinant is not a zero divisor, for instance a unit. Then every
coordinate of `x` is algebraic over `R`. -/
theorem isAlgebraic_of_aeval_jacobian_mem_nonZeroDivisors {R A σ : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A] [Fintype σ] [DecidableEq σ] {p : σ → MvPolynomial σ R} {x : σ → A}
    (hx : ∀ i, aeval x (p i) = 0) (hJ : aeval x (jacobian p) ∈ nonZeroDivisors A) (i : σ) :
    IsAlgebraic R (x i) := by
  -- Inverting the Jacobian determinant makes it a unit, and `A` embeds in the localization.
  let B := Localization.Away (aeval x (jacobian p))
  have hB : Function.Injective (algebraMap A B) :=
    IsLocalization.injective B (Submonoid.powers_le.mpr hJ)
  have hy (j : σ) : aeval (algebraMap A B ∘ x) (p j) = 0 := by
    rw [aeval_algebraMap_apply, hx, map_zero]
  have hu : IsUnit (aeval (algebraMap A B ∘ x) (jacobian p)) := by
    rw [aeval_algebraMap_apply]
    exact IsLocalization.Away.algebraMap_isUnit _
  rw [← isAlgebraic_algebraMap_iff hB]
  -- The Jacobian-open algebra is étale, hence quasi-finite, hence algebraic over `R`.
  simpa using (Algebra.IsAlgebraic.isAlgebraic (R := R)
    (JacobianOpenAlgebra.ofMvPolynomial p (X i))).algHom (JacobianOpenAlgebra.lift _ hy hu)

end TauCeti
