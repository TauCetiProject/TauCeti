/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WordSeries.Recognizable
public import TauCeti.RingTheory.WordSeries.Support
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Hadamard products of word series

The *Hadamard product* of two series in noncommuting letters is their coefficientwise product. It is
associative, with identity the sum `mk 1` of all words rather than `1`, and over a commutative
semiring it is commutative and bilinear. The Hadamard product of the characteristic series of two
languages is the characteristic series of their intersection. Over a commutative semiring, the
Hadamard product of two recognizable series is recognizable.

## Main definitions

* `TauCeti.WordSeries.hadamard`: the Hadamard product.
* `TauCeti.WordSeries.hadamardBilin`: the Hadamard product as an `R`-bilinear map.

## Main results

* `TauCeti.WordSeries.hadamard_comm`, `TauCeti.WordSeries.hadamard_assoc`,
  `TauCeti.WordSeries.mk_one_hadamard`: the Hadamard product is commutative and associative with
  identity `mk 1`.
* `TauCeti.WordSeries.hadamard_ofLanguage`: the Hadamard product of characteristic series is the
  characteristic series of the intersection.
* `TauCeti.WordSeries.support_hadamard`: without zero divisors, the support of a Hadamard product is
  the intersection of the supports.
* `TauCeti.WordSeries.IsRecognizable.hadamard`: over a commutative semiring, Hadamard products of
  recognizable series are recognizable.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999, §6.6,
  p. 207.
* J. Berstel, C. Reutenauer, *Noncommutative Rational Series with Applications*, Cambridge
  University Press, 2011, Chapter 1, for Hadamard products of recognizable series.
* The definition is adapted from `NCPowerSeries.hadamard` in
  `EnumerativeCombinatorics/Definitions.lean` of the Axiom formalization of Stanley's book,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, by Colin Defant (Apache-2.0).
* The lemmas follow those of `PowerSeries.hadamard` in `TauCeti.RingTheory.PowerSeries.Hadamard`.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

variable {ι R : Type*}

/-- The Hadamard product of two word series: their coefficientwise product. -/
def hadamard [Mul R] (f g : WordSeries ι R) : WordSeries ι R :=
  mk fun w => coeff w f * coeff w g

@[simp] theorem coeff_hadamard [Mul R] (w : FreeMonoid ι) (f g : WordSeries ι R) :
    coeff w (hadamard f g) = coeff w f * coeff w g := coeff_mk ..

/-- The Hadamard product is commutative. -/
theorem hadamard_comm [CommMagma R] (f g : WordSeries ι R) : hadamard f g = hadamard g f := by
  ext w
  simp [mul_comm]

/-- The Hadamard product is associative. -/
theorem hadamard_assoc [Semigroup R] (f g h : WordSeries ι R) :
    hadamard (hadamard f g) h = hadamard f (hadamard g h) := by
  ext w
  simp [mul_assoc]

/-- The sum `mk 1` of all words is a left identity of the Hadamard product. -/
@[simp] theorem mk_one_hadamard [MulOneClass R] (f : WordSeries ι R) : hadamard (mk 1) f = f := by
  ext w
  simp

/-- The sum `mk 1` of all words is a right identity of the Hadamard product. -/
@[simp] theorem hadamard_mk_one [MulOneClass R] (f : WordSeries ι R) : hadamard f (mk 1) = f := by
  ext w
  simp

section MulZeroClass

variable [MulZeroClass R]

@[simp] theorem zero_hadamard (f : WordSeries ι R) : hadamard 0 f = 0 := by
  ext w
  simp

@[simp] theorem hadamard_zero (f : WordSeries ι R) : hadamard f 0 = 0 := by
  ext w
  simp

/-- The Hadamard product with a multiple of a word picks out the coefficient of that word. -/
@[simp] theorem monomial_hadamard (w : FreeMonoid ι) (r : R) (f : WordSeries ι R) :
    hadamard (monomial w r) f = monomial w (r * coeff w f) := by
  classical
  ext v
  by_cases h : v = w <;> simp [h]

/-- The Hadamard product with a multiple of a word picks out the coefficient of that word. -/
@[simp] theorem hadamard_monomial (w : FreeMonoid ι) (r : R) (f : WordSeries ι R) :
    hadamard f (monomial w r) = monomial w (coeff w f * r) := by
  classical
  ext v
  by_cases h : v = w <;> simp [h]

/-- The support of a Hadamard product is contained in the intersection of the supports. -/
theorem support_hadamard_le (f g : WordSeries ι R) :
    support (hadamard f g) ≤ support f ⊓ support g := by
  refine Language.le_def.mpr fun l hl => ?_
  rw [mem_support, coeff_hadamard] at hl
  exact Language.mem_inf.mpr ⟨mem_support.mpr (left_ne_zero_of_mul hl),
    mem_support.mpr (right_ne_zero_of_mul hl)⟩

/-- Without zero divisors, the support of a Hadamard product is the intersection of the
supports. -/
@[simp] theorem support_hadamard [NoZeroDivisors R] (f g : WordSeries ι R) :
    support (hadamard f g) = support f ⊓ support g := by
  ext l
  simp

end MulZeroClass

/-- The Hadamard product of characteristic series is the characteristic series of the
intersection. -/
@[simp] theorem hadamard_ofLanguage [MulZeroOneClass R] (L M : Language ι) :
    hadamard (ofLanguage R L) (ofLanguage R M) = ofLanguage R (L ⊓ M) := by
  classical
  ext w
  by_cases h : w.toList ∈ L <;> simp [h]

section Semiring

variable [Semiring R]

/-- The Hadamard product with a constant series is the constant series of the product of the
constant coefficients. -/
@[simp] theorem C_hadamard (r : R) (f : WordSeries ι R) :
    hadamard (C r) f = C (r * constantCoeff f) := by
  rw [constantCoeff_apply, ← monomial_one_eq_C r, monomial_hadamard, monomial_one_eq_C]

/-- The Hadamard product with a constant series is the constant series of the product of the
constant coefficients. -/
@[simp] theorem hadamard_C (r : R) (f : WordSeries ι R) :
    hadamard f (C r) = C (constantCoeff f * r) := by
  rw [constantCoeff_apply, ← monomial_one_eq_C r, hadamard_monomial, monomial_one_eq_C]

/-- The constant series `1` is not an identity of the Hadamard product: it keeps only the constant
coefficient. -/
@[simp] theorem one_hadamard (f : WordSeries ι R) : hadamard 1 f = C (constantCoeff f) := by
  simpa using C_hadamard 1 f

/-- The constant series `1` is not an identity of the Hadamard product: it keeps only the constant
coefficient. -/
@[simp] theorem hadamard_one (f : WordSeries ι R) : hadamard f 1 = C (constantCoeff f) := by
  simpa using hadamard_C 1 f

/-- The Hadamard product with a letter keeps only the coefficient of that letter. -/
@[simp] theorem X_hadamard (i : ι) (f : WordSeries ι R) :
    hadamard (X i) f = monomial (FreeMonoid.of i) (coeff (FreeMonoid.of i) f) := by
  simp [X_def]

/-- The Hadamard product with a letter keeps only the coefficient of that letter. -/
@[simp] theorem hadamard_X (i : ι) (f : WordSeries ι R) :
    hadamard f (X i) = monomial (FreeMonoid.of i) (coeff (FreeMonoid.of i) f) := by
  simp [X_def]

end Semiring

section Bilinear

theorem add_hadamard [NonUnitalNonAssocSemiring R] (f₁ f₂ g : WordSeries ι R) :
    hadamard (f₁ + f₂) g = hadamard f₁ g + hadamard f₂ g := by
  ext w
  simp [add_mul]

theorem hadamard_add [NonUnitalNonAssocSemiring R] (f g₁ g₂ : WordSeries ι R) :
    hadamard f (g₁ + g₂) = hadamard f g₁ + hadamard f g₂ := by
  ext w
  simp [mul_add]

variable {S : Type*} [Semiring S] [NonUnitalNonAssocSemiring R] [Module S R]

@[simp] theorem smul_hadamard [IsScalarTower S R R] (r : S) (f g : WordSeries ι R) :
    hadamard (r • f) g = r • hadamard f g := by
  ext w
  simp [smul_mul_assoc]

@[simp] theorem hadamard_smul [SMulCommClass S R R] (r : S) (f g : WordSeries ι R) :
    hadamard f (r • g) = r • hadamard f g := by
  ext w
  simp [mul_smul_comm]

end Bilinear

/-- The Hadamard product as an `R`-bilinear map. -/
def hadamardBilin [CommSemiring R] : WordSeries ι R →ₗ[R] WordSeries ι R →ₗ[R] WordSeries ι R :=
  LinearMap.mk₂ R hadamard add_hadamard smul_hadamard hadamard_add hadamard_smul

@[simp] theorem hadamardBilin_apply [CommSemiring R] (f g : WordSeries ι R) :
    hadamardBilin f g = hadamard f g := LinearMap.mk₂_apply ..

open scoped Kronecker in
/-- Over a commutative semiring, Hadamard products of recognizable series are recognizable. -/
theorem IsRecognizable.hadamard [CommSemiring R] {f g : WordSeries ι R} (hf : IsRecognizable f)
    (hg : IsRecognizable g) : IsRecognizable (hadamard f g) := by
  obtain ⟨σ, _, _, L, rfl⟩ := isRecognizable_def.mp hf
  obtain ⟨τ, _, _, L', rfl⟩ := isRecognizable_def.mp hg
  -- The states are the pairs of states, and the matrices are the Kronecker products.
  refine isRecognizable_of_forall_coeff_of_mul
    (fun p : σ × τ => WordSeries.hadamard (L.stateSeries p.1) (L'.stateSeries p.2))
    (fun i => L.μ (.of i) ⊗ₖ L'.μ (.of i)) (fun i w ⟨s, t⟩ => ?_) (fun p => L.row p.1 * L'.row p.2)
    (fun w => ?_)
  · simp only [coeff_hadamard, L.coeff_mul_stateSeries, L'.coeff_mul_stateSeries,
      Fintype.sum_mul_sum, Fintype.sum_prod_type, Matrix.kronecker_apply, mul_mul_mul_comm]
  · simp only [coeff_hadamard, L.coeff_toSeries_eq_sum, L'.coeff_toSeries_eq_sum,
      Fintype.sum_mul_sum, Fintype.sum_prod_type, mul_mul_mul_comm]

end TauCeti.WordSeries
