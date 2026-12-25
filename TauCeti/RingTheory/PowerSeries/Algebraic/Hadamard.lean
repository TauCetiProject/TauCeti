/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Defs
public import TauCeti.RingTheory.PowerSeries.Hadamard
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.PowerSeries.Algebraic.Basic
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Catalan
import TauCeti.RingTheory.PowerSeries.Exp.Transcendental
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import TauCeti.RingTheory.PowerSeries.Rational

/-!
# The Hadamard product of a rational and an algebraic power series

Let `R` be a domain of characteristic `0`. If `f` is a rational power series over `R`, that is
`f * Q = P` for polynomials `P` and `Q ≠ 0`, and `g` is a power series algebraic over `R[X]`, then
the Hadamard product `hadamard f g`, the series of the products of the coefficients, is algebraic
over `R[X]`. The Hadamard product of two algebraic series need not be algebraic in characteristic
`0`: the Hadamard square of `(1 - 4X)^(-1/2)` is not.

Over an algebraically closed field, partial fractions write `f` as a linear combination of
polynomials and of the series `∑ (m + n).choose m cⁿ Xⁿ = (1 - c X)⁻⁽ᵐ⁺¹⁾`. The Hadamard product of
a polynomial with any series is a polynomial, and `m!` times the Hadamard product of
`(1 - c X)⁻⁽ᵐ⁺¹⁾` with `g` is the `m`th derivative of `Xᵐ g(c X)`, which is algebraic. In general
the coefficients are extended to an algebraic closure of the fraction field of `R`, which does not
change algebraicity.

## Main results

* `PowerSeries.isAlgebraic_hadamard_of_mul_eq`: over a domain of characteristic `0`, the Hadamard
  product of a rational and an algebraic series is algebraic.
* `PowerSeries.isAlgebraic_mk_choose_mul_pow_hadamard`: over a domain in which `m! ≠ 0`, the
  Hadamard product of `∑ (m + n).choose m cⁿ Xⁿ` and an algebraic series is algebraic.
* `PowerSeries.isAlgebraic_coe_hadamard`: the Hadamard product of a polynomial and any series is
  algebraic, over any nontrivial commutative ring.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press, 2023,
  Proposition 6.1.11 and the example of a Hadamard square, p. 182.
* S. K. Lando, *Lectures on Generating Functions*, American Mathematical Society, 2003,
  Theorem 4.15, p. 57.

Both sources take the coefficients in a field; here they lie in a domain. The formalization
`COMB/DFinite/RationalHadamard.lean` in B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), proves the theorem over a field of characteristic `0`.
-/

public section

open scoped Polynomial

namespace PowerSeries

/-! ### Algebraicity of Hadamard products -/

/-- Over a nontrivial commutative ring, the Hadamard product of a polynomial and an arbitrary power
series is algebraic. -/
theorem isAlgebraic_coe_hadamard {R : Type*} [CommRing R] [Nontrivial R] (P : R[X]) (f : R⟦X⟧) :
    IsAlgebraic R[X] (hadamard P f) := by
  have h : hadamard P f = algebraMap R[X] R⟦X⟧
      (∑ i ∈ P.support, Polynomial.monomial i (P.coeff i * coeff i f)) := by
    ext n
    rw [algebraMap_polynomial_powerSeries]
    simp +contextual [coeff_monomial]
  rw [h]
  exact isAlgebraic_algebraMap _

/-- Let `R` be a domain in which `m! ≠ 0`. The Hadamard product of
`∑ (m + n).choose m cⁿ Xⁿ = (1 - c X)⁻⁽ᵐ⁺¹⁾` and an algebraic series is algebraic, for every
`c : R`. -/
theorem isAlgebraic_mk_choose_mul_pow_hadamard {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (hm : (m.factorial : R) ≠ 0) (c : R) {g : R⟦X⟧} (hg : IsAlgebraic R[X] g) :
    IsAlgebraic R[X] (hadamard (mk fun n ↦ ((m + n).choose m : R) * c ^ n) g) := by
  refine .of_smul (y := algebraMap R R[X] m.factorial) (mem_nonZeroDivisors_of_ne_zero <|
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R R[X])).mpr hm) ?_
  rw [algebraMap_smul, factorial_smul_hadamard_mk_choose]
  have hX : IsAlgebraic R[X] (X ^ m : R⟦X⟧) := by
    simpa [algebraMap_polynomial_powerSeries] using
      isAlgebraic_algebraMap (A := R⟦X⟧) (Polynomial.X ^ m : R[X])
  exact Function.Iterate.rec (fun f : R⟦X⟧ ↦ IsAlgebraic R[X] f)
    (hX.mul (isAlgebraic_rescale c hg)) (fun _ ↦ isAlgebraic_derivative) m

/-- **The Hadamard product of a rational and an algebraic series is algebraic.** Let `R` be a domain
of characteristic `0`, let `f` be a power series over `R` with `f * Q = P` for polynomials `P` and
`Q ≠ 0`, and let `g` be a power series algebraic over `R[X]`. Then `hadamard f g` is algebraic over
`R[X]`. The constant coefficient of `Q` may be zero. -/
theorem isAlgebraic_hadamard_of_mul_eq {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {f g : R⟦X⟧} {P Q : R[X]} (hQ : Q ≠ 0) (h : f * (Q : R⟦X⟧) = P) (hg : IsAlgebraic R[X] g) :
    IsAlgebraic R[X] (hadamard f g) := by
  -- Extend the coefficients to an algebraically closed field, over which `Q` splits.
  let L := AlgebraicClosure (FractionRing R)
  have := FaithfulSMul.trans R (FractionRing R) L
  have hinj := FaithfulSMul.algebraMap_injective R L
  have : CharZero L := charZero_of_injective_algebraMap hinj
  rw [← isAlgebraic_map_algebraMap_iff (S := L)] at hg ⊢
  rw [map_hadamard]
  have hf := mem_span_coe_union_mk_choose_of_mul_eq (f := map (algebraMap R L) f)
    (P := P.map (algebraMap R L)) ((Polynomial.map_ne_zero_iff hinj).mpr hQ) (IsAlgClosed.splits _)
    (by rw [Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe, ← map_mul, h])
  generalize map (algebraMap R L) f = F at hf ⊢
  induction hf using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨p, rfl⟩ | ⟨x, rfl⟩ := hF
    · exact isAlgebraic_coe_hadamard p _
    · exact isAlgebraic_mk_choose_mul_pow_hadamard
        (Nat.cast_ne_zero.mpr x.1.factorial_ne_zero) x.2 hg
  | zero => simpa only [zero_hadamard] using isAlgebraic_zero
  | add F₁ F₂ _ _ h₁ h₂ => simpa only [add_hadamard] using h₁.add h₂
  | smul c F _ hF =>
    simpa only [smul_hadamard, algebraMap_smul] using hF.smul (algebraMap L L[X] c)

/-! ### Examples -/

section Examples

/-- The Hadamard product `∑ (n + 1) Cₙ Xⁿ` of `(1 - X)⁻²` and the generating series `C = ∑ Cₙ Xⁿ`
of the Catalan numbers is algebraic. -/
example {f : ℚ⟦X⟧} (hf : f * (1 - X) ^ 2 = 1) :
    IsAlgebraic ℚ[X] (hadamard f (map (Nat.castRingHom ℚ) catalanSeries)) := by
  refine isAlgebraic_hadamard_of_mul_eq (P := 1) (Q := (1 - Polynomial.X) ^ 2)
    (pow_ne_zero 2 fun h ↦ ?_) (by simpa using hf)
    ⟨Polynomial.C Polynomial.X * Polynomial.X ^ 2 - Polynomial.X + 1, fun h ↦ ?_, ?_⟩
  · simpa using congrArg (Polynomial.eval 0) h
  · simpa using congrArg (Polynomial.eval 0) h
  · simpa [algebraMap_polynomial_powerSeries] using X_mul_map_catalanSeries_sq_sub_add_one ℚ

/-- The Hadamard product of `(1 - X)⁻² = (∑ Xⁿ)²` and the Catalan series `C` is the derivative of
`X C`. -/
example : hadamard (mk 1 ^ 2) (map (Nat.castRingHom ℚ) catalanSeries) =
    d⁄dX (X * map (Nat.castRingHom ℚ) catalanSeries) := by
  rw [mk_one_sq]
  ext n
  rw [coeff_hadamard, coeff_mk, coeff_derivative, coeff_succ_X_mul, mul_comm]

/-- The Hadamard product `y = C(2X)` of `(1 - 2X)⁻¹ = ∑ 2ⁿ Xⁿ` and the Catalan series `C` satisfies
`2X y² - y + 1 = 0`. -/
example : 2 * X * hadamard (mk ((2 : ℚ) ^ ·)) (map (Nat.castRingHom ℚ) catalanSeries) ^ 2 -
    hadamard (mk ((2 : ℚ) ^ ·)) (map (Nat.castRingHom ℚ) catalanSeries) + 1 = 0 := by
  have h := congrArg (rescale (2 : ℚ)) (X_mul_map_catalanSeries_sq_sub_add_one ℚ)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_zero, rescale_X, map_ofNat] at h
  rwa [mk_pow_hadamard]

/-- The algebraicity of the second factor cannot be dropped: the Hadamard product of `(1 - X)⁻¹` and
the exponential series is the exponential series, which is transcendental. -/
example : ¬ IsAlgebraic ℚ[X] (hadamard (mk 1) (exp ℚ)) := by
  rw [mk_one_hadamard]
  exact transcendental_exp ℚ

end Examples

end PowerSeries
