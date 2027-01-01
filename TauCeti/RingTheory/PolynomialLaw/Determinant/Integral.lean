/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import TauCeti.RingTheory.PolynomialLaw.Determinant
import Mathlib.RingTheory.Polynomial.IsIntegral
import TauCeti.Algebra.Polynomial.AlgebraMap

/-!
# Integrality of the characteristic polynomial of a determinant

Let `D` be a `d`-dimensional determinant on an `A`-algebra `R`, in the sense of Chenevier, and let
`χ(x, X)` be its characteristic polynomial at `x ∈ R`. For a polynomial `q` over `A`, the element
`X - x` of `R[X]` divides `q(X) - q(x)`. Since `D` is multiplicative after scalar extension to
`A[X]`, it follows that `χ(x, X)` divides `χ(q(x), q(X))`. If `q(x) = 0` the latter is `q ^ d`. So
if `x` is a root of a monic polynomial over a ring `O` with an algebra map `O → A`, the monic
polynomial `χ(x, X)` divides a monic polynomial with coefficients in the image of `O`, and its
coefficients are integral over `O`.

## Main results

* `TauCeti.Determinant.charpoly_dvd_charpoly_aeval_comp`: the divisibility
  `χ(x, X) ∣ χ(q(x), q(X))`.
* `TauCeti.Determinant.isIntegral_coeff_charpoly`: the characteristic polynomial of an integral
  element has integral coefficients.

`Matrix.charpoly_dvd_charpoly_aeval_comp` and `Matrix.isIntegral_charpoly_coeff` are deduced from
these for the determinant of matrices.

## References

* [G. Chenevier, *The `p`-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*](https://arxiv.org/abs/0809.0415)
* The divisibility generalises `New.charpoly_dvd_charpoly_aeval_comp` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), in
  `src/Lib/General/LinearAlgebra/MatrixPolynomials.lean`, and its proof follows the one given there.
-/

public section

open Polynomial TensorProduct

namespace TauCeti.Determinant

variable {A : Type*} [CommRing A] {d : ℕ}

/-- The characteristic polynomial of `x` divides `χ ∘ q`, with `χ` the characteristic polynomial
of `q(x)`. -/
theorem charpoly_dvd_charpoly_aeval_comp {R : Type*} [Semiring R] [Algebra A R]
    (D : Determinant A R d) (x : R) (q : A[X]) :
    D.charpoly x ∣ (D.charpoly (aeval x q)).comp q := by
  have hX : aeval ((X : A[X]) ⊗ₜ[A] (1 : R)) q = q ⊗ₜ 1 := by
    simpa using aeval_algHom_apply (Algebra.TensorProduct.includeLeft : A[X] →ₐ[A] A[X] ⊗[A] R) X q
  have hx : aeval ((1 : A[X]) ⊗ₜ[A] x) q = 1 ⊗ₜ aeval x q := by
    simpa using aeval_algHom_apply (Algebra.TensorProduct.includeRight (A := A[X])) x q
  have hc : Commute ((X : A[X]) ⊗ₜ[A] (1 : R)) (1 ⊗ₜ x) :=
    (Commute.one_right (X : A[X])).tmul (Commute.one_left x)
  have h : (X : A[X]) ⊗ₜ[A] (1 : R) - 1 ⊗ₜ x ∣ q ⊗ₜ 1 - 1 ⊗ₜ aeval x q := by
    simpa only [hX, hx] using hc.sub_dvd_aeval_sub_aeval q
  have hD := map_dvd (Algebra.TensorProduct.rid A A A[X]) (map_dvd (D.toFunMonoidHom A[X]) h)
  rwa [coe_toFunMonoidHom, ← aeval_charpoly, ← aeval_charpoly, aeval_X_left_apply,
    ← comp_eq_aeval] at hD

/-- The coefficients of the characteristic polynomial of an integral element are integral. -/
theorem isIntegral_coeff_charpoly {O R : Type*} [CommRing O] [Ring R] [Algebra O A] [Algebra A R]
    [Algebra O R] [IsScalarTower O A R] (D : Determinant A R d) {x : R} (hx : IsIntegral O x)
    (i : ℕ) : IsIntegral O ((D.charpoly x).coeff i) := by
  obtain ⟨f, hf, hfx⟩ := hx
  refine isIntegral_coeff_of_dvd (f ^ d) _ (hf.pow _) (D.charpoly_monic x) ?_ i
  have h0 : aeval x (f.map (algebraMap O A)) = 0 := by rw [aeval_map_algebraMap, aeval_def, hfx]
  simpa [h0] using D.charpoly_dvd_charpoly_aeval_comp x (f.map (algebraMap O A))

end TauCeti.Determinant
