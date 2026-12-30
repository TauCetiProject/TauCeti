/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.IntegralForm
public import Mathlib.RingTheory.DividedPowerAlgebra.Init
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The rank-one divided power algebra

For a commutative ring `R`, the divided power algebra `R⟨t⟩ = Γ_R(R)` of the free module of rank
one is the divided-power polynomial algebra in one variable `t = γ₁`. Its elements are finite
sums `∑ aₙ γₙ` of the divided powers `γₙ = dp R n 1`, multiplied by
`γₘ γₙ = (m + n).choose m • γₘ₊ₙ`. Over `ℤ` it is the lattice of rational polynomials
`∑ aₙ tⁿ / n!` with integer coefficients, and in general it is the scalar extension of this lattice.
This file establishes these descriptions:

* the elements `γₙ` form an `R`-basis of `Γ_R(R)`, for every commutative ring `R`, including the
  zero ring and rings of positive characteristic;
* algebra maps out of `Γ_R(R)` are given by sequences `(sₙ)` with `s₀ = 1` and
  `sₘ sₙ = (m + n).choose m • sₘ₊ₙ`, and two of them agree as soon as they agree on every `γₙ`;
* `Γ_ℤ(ℤ)` is isomorphic to the subring `L` of `ℚ[X]` spanned by the `Xⁿ / n!`, taking `γₙ` to
  `Xⁿ / n!`, and `Γ_R(R)` is isomorphic to the scalar extension `R ⊗[ℤ] L` of this lattice,
  compatibly with the bases;
* over a `ℚ`-algebra `R`, `Γ_R(R)` is the polynomial ring `R[X]`, with `γₙ` going to `Xⁿ / n!`.

Integrally the divided powers are not powers of `t`: over `ZMod 2` one has
`γ₁ ^ 2 = 2 • γ₂ = 0` although `γ₂` is a basis vector. This is the coefficient ring of the
relative divided-power forms on simplices used in Deligne's construction of `ℓ`-adic homotopy
types.

## Main declarations

* `DividedPowerAlgebra.liftRankOne`: the algebra map `Γ_R(R) → A` with `γₙ ↦ sₙ`, and
  `DividedPowerAlgebra.algHom_ext_dp_at_one`: algebra maps agreeing on every `γₙ` are equal.
* `DividedPowerAlgebra.span_range_dp_at_one` and `DividedPowerAlgebra.linearIndependent_dp_at_one`:
  the `γₙ` span `Γ_R(R)` and are linearly independent.
* `DividedPowerAlgebra.basisDpAtOne`: the resulting basis `n ↦ dp R n 1` of `Γ_R(R)`.
* `DividedPowerAlgebra.dp_ne_zero_of_apply_pow_ne_zero`: in any `Γ_R(M)`, `dp R n m ≠ 0` when some
  linear functional `f` has `f m ^ n ≠ 0`.
* `DividedPowerAlgebra.dp_one_mul_dp`: `γ₁ γₙ = (n + 1) • γₙ₊₁`, in any divided power algebra.
* `DividedPowerAlgebra.integralFormEquiv`: the isomorphism
  `Γ_R(R) ≃ₐ[R] R ⊗[ℤ] TauCeti.Associative.dividedPowerIntegralForm X`, taking `γₙ` to the
  specialization of `Xⁿ / n!`.
* `DividedPowerAlgebra.intEquivIntegralForm`: the isomorphism of `Γ_ℤ(ℤ)` with the subring of
  `ℚ[X]` spanned by the `Xⁿ / n!`.
* `DividedPowerAlgebra.polynomialEquiv`: over a `ℚ`-algebra, `Γ_R(R) ≃ₐ[R] R[X]`, with
  `γₙ ↦ Xⁿ / n!`.

## References

* [P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), (5.1.1)]
* [P. Berthelot, A. Ogus, *Notes on crystalline cohomology* (1978), §3]
* The ambient `DividedPowerAlgebra`, its generators `dp` and the universal property `lift'` are
  the Mathlib formalization by Antoine Chambert-Loir and María Inés de Frutos-Fernández.
-/

public section

noncomputable section

open Finset Polynomial Submodule TensorProduct TauCeti.Associative

namespace DividedPowerAlgebra

section Semiring

variable {R : Type*} [CommSemiring R] {A : Type*} [CommSemiring A] [Algebra R A]

/-- In any divided power algebra, `γ₁(m) γₙ(m) = (n + 1) • γₙ₊₁(m)`. In the rank-one algebra this
is `t γₙ = (n + 1) • γₙ₊₁` for the coordinate `t = γ₁`. -/
theorem dp_one_mul_dp {M : Type*} [AddCommMonoid M] [Module R M] (n : ℕ) (m : M) :
    dp R 1 m * dp R n m = (n + 1) • dp R (n + 1) m := by
  rw [dp_mul, add_comm 1 n, Nat.choose_one_right]

/-- Every divided power in the rank-one algebra is a multiple of a divided power of `1`. -/
theorem dp_eq_smul_dp_at_one (n : ℕ) (r : R) : dp R n r = r ^ n • dp R n (1 : R) := by
  rw [← dp_smul, smul_eq_mul, mul_one]

/-- Algebra maps out of the rank-one divided power algebra are determined by their values on the
divided powers `γₙ = dp R n 1`. -/
@[ext high]
theorem algHom_ext_dp_at_one {f g : DividedPowerAlgebra R R →ₐ[R] A}
    (h : ∀ n, f (dp R n 1) = g (dp R n 1)) : f = g :=
  algHom_ext fun n r ↦ by rw [dp_eq_smul_dp_at_one, map_smul, map_smul, h]

/-- The algebra map out of the rank-one divided power algebra sending `γₙ` to `s n`, for a
sequence `s` satisfying the divided-power relations `s 0 = 1` and
`s m * s n = (m + n).choose m • s (m + n)`. -/
def liftRankOne (s : ℕ → A) (hs₀ : s 0 = 1)
    (hs : ∀ m n, s m * s n = (m + n).choose m • s (m + n)) :
    DividedPowerAlgebra R R →ₐ[R] A :=
  lift' (f := fun nr ↦ nr.2 ^ nr.1 • s nr.1)
    (fun r ↦ by simp [hs₀])
    (fun n r m ↦ by simp [mul_pow, mul_smul])
    (fun m n r ↦ by
      simp only [smul_mul_smul_comm, hs, ← pow_add]
      exact smul_comm _ _ _)
    (fun n u v ↦ by
      simp only [add_pow', Finset.sum_smul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      simp only [smul_mul_smul_comm, hs, mem_antidiagonal.mp hkl]
      rw [smul_comm (u ^ kl.1 * v ^ kl.2), smul_assoc])

/-- The value of `liftRankOne` on a divided power `γₙ(r) = rⁿ • γₙ`. -/
@[simp]
theorem liftRankOne_dp (s : ℕ → A) (hs₀ : s 0 = 1)
    (hs : ∀ m n, s m * s n = (m + n).choose m • s (m + n)) (n : ℕ) (r : R) :
    liftRankOne s hs₀ hs (dp R n r) = r ^ n • s n :=
  lift'_apply_dp _ _ _ _ n r

/-- `liftRankOne` sends `γₙ` to `s n`. -/
theorem liftRankOne_dp_at_one (s : ℕ → A) (hs₀ : s 0 = 1)
    (hs : ∀ m n, s m * s n = (m + n).choose m • s (m + n)) (n : ℕ) :
    liftRankOne s hs₀ hs (dp R n (1 : R)) = s n := by
  simp

/-- The divided powers `γₙ = dp R n 1` span the rank-one divided power algebra. -/
theorem span_range_dp_at_one (R : Type*) [CommSemiring R] :
    span R (Set.range fun n ↦ dp R n (1 : R)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using DividedPowerAlgebra.induction_on with
  | C a =>
    rw [Algebra.algebraMap_eq_smul_one, ← dp_zero (R := R) (m := (1 : R))]
    exact smul_mem _ a (subset_span ⟨0, rfl⟩)
  | add x y hx hy => exact add_mem hx hy
  | dp x n r hx =>
    rw [dp_eq_smul_dp_at_one, mul_smul_comm]
    refine smul_mem _ _ ?_
    induction hx using span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      rw [dp_mul]
      exact nsmul_mem (subset_span (Set.mem_range_self (k + n))) _
    | zero => simp
    | add y z _ _ hy hz => simpa [add_mul] using add_mem hy hz
    | smul a y _ hy => simpa [smul_mul_assoc] using smul_mem _ a hy

end Semiring

section Ring

variable (R : Type*) [CommRing R]

/-- The algebra map `Γ_R(R) → R ⊗[ℤ] Γ_ℤ(ℤ)` sending `γₙ` to the specialization of `Xⁿ / n!`.
It is the forward map of `integralFormEquiv`. -/
private def toIntegralForm :
    DividedPowerAlgebra R R →ₐ[R] R ⊗[ℤ] dividedPowerIntegralForm (X : ℚ[X]) :=
  liftRankOne (dividedPowerSpecialization R X) (dividedPowerSpecialization_zero R X)
    (dividedPowerSpecialization_mul R X)

private theorem toIntegralForm_dp (n : ℕ) (r : R) :
    toIntegralForm R (dp R n r) = r ^ n • dividedPowerSpecialization R X n :=
  liftRankOne_dp _ _ _ n r

private theorem toIntegralForm_dp_at_one (n : ℕ) :
    toIntegralForm R (dp R n (1 : R)) = dividedPowerSpecialization R X n :=
  liftRankOne_dp_at_one _ _ _ n

/-- The divided powers `γₙ = dp R n 1` are linearly independent over every commutative ring `R`,
including rings in which the factorials `n!` vanish. -/
theorem linearIndependent_dp_at_one : LinearIndependent R fun n ↦ dp R n (1 : R) := by
  refine LinearIndependent.of_comp (toIntegralForm R).toLinearMap ?_
  convert (dividedPowerSpecializationBasis R _
    TauCeti.linearIndependent_int_dividedPower_X).linearIndependent using 1
  ext n
  simp [toIntegralForm_dp_at_one]

/-- The basis `n ↦ γₙ = dp R n 1` of the rank-one divided power algebra. -/
def basisDpAtOne : Module.Basis ℕ R (DividedPowerAlgebra R R) :=
  .mk (linearIndependent_dp_at_one R) (span_range_dp_at_one R).ge

@[simp]
theorem basisDpAtOne_apply (n : ℕ) : basisDpAtOne R n = dp R n (1 : R) :=
  Module.Basis.mk_apply _ _ n

/-- Over a nonzero ring no divided power `γₙ` vanishes, even when `n!` does. -/
theorem dp_at_one_ne_zero [Nontrivial R] (n : ℕ) : dp R n (1 : R) ≠ 0 := by
  simpa using (basisDpAtOne R).ne_zero n

variable {R} in
/-- A divided power `dp R n m` is nonzero as soon as some linear functional `f` has
`f m ^ n ≠ 0`, for instance `f m = 1` over a nonzero ring. -/
theorem dp_ne_zero_of_apply_pow_ne_zero {M : Type*} [AddCommMonoid M] [Module R M]
    {f : M →ₗ[R] R} {m : M} {n : ℕ} (h : f m ^ n ≠ 0) : dp R n m ≠ 0 := by
  intro h₀
  apply h
  simpa [map_apply_dp, dp_eq_smul_dp_at_one n (f m), ← basisDpAtOne_apply] using
    congr((basisDpAtOne R).repr (map R f $h₀) n)

/-- The rank-one divided power algebra `Γ_R(R)` is the scalar extension of the integral lattice
spanned by the `Xⁿ / n!` in `ℚ[X]`: the isomorphism takes `γₙ` to the specialization
`1 ⊗ Xⁿ / n!`. -/
def integralFormEquiv :
    DividedPowerAlgebra R R ≃ₐ[R] R ⊗[ℤ] dividedPowerIntegralForm (X : ℚ[X]) :=
  .ofBijective (toIntegralForm R) <| by
    let b := dividedPowerSpecializationBasis R _ TauCeti.linearIndependent_int_dividedPower_X
    have h : (toIntegralForm R).toLinearMap =
        ((basisDpAtOne R).equiv b (Equiv.refl ℕ)).toLinearMap :=
      (basisDpAtOne R).ext fun n ↦ by
        simpa [b, toIntegralForm_dp_at_one] using
          ((basisDpAtOne R).equiv_apply n b (Equiv.refl ℕ)).symm
    rw [← AlgHom.coe_toLinearMap, h]
    exact LinearEquiv.bijective _

@[simp]
theorem integralFormEquiv_dp (n : ℕ) (r : R) :
    integralFormEquiv R (dp R n r) = r ^ n • dividedPowerSpecialization R X n := by
  simp [integralFormEquiv, toIntegralForm_dp]

theorem integralFormEquiv_dp_at_one (n : ℕ) :
    integralFormEquiv R (dp R n (1 : R)) = dividedPowerSpecialization R X n := by
  simp

@[simp]
theorem integralFormEquiv_symm_dividedPowerSpecialization (n : ℕ) :
    (integralFormEquiv R).symm (dividedPowerSpecialization R X n) = dp R n (1 : R) := by
  rw [AlgEquiv.symm_apply_eq, integralFormEquiv_dp_at_one]

end Ring

/-- The rank-one divided power algebra over `ℤ` is the subring of `ℚ[X]` spanned by the
polynomials `Xⁿ / n!`, with `γₙ` going to `Xⁿ / n!`. -/
def intEquivIntegralForm :
    DividedPowerAlgebra ℤ ℤ ≃ₐ[ℤ] dividedPowerIntegralForm (X : ℚ[X]) :=
  (integralFormEquiv ℤ).trans (Algebra.TensorProduct.lid ℤ _)

@[simp]
theorem coe_intEquivIntegralForm_dp (n : ℕ) (m : ℤ) :
    (intEquivIntegralForm (dp ℤ n m) : ℚ[X]) = m ^ n • dividedPower n (X : ℚ[X]) := by
  simp [intEquivIntegralForm, dividedPowerSpecialization_def]

@[simp]
theorem intEquivIntegralForm_dp_at_one (n : ℕ) :
    intEquivIntegralForm (dp ℤ n 1) = dividedPowerIntegral (X : ℚ[X]) n := by
  ext
  simp

@[simp]
theorem intEquivIntegralForm_symm_dividedPowerIntegral (n : ℕ) :
    intEquivIntegralForm.symm (dividedPowerIntegral (X : ℚ[X]) n) = dp ℤ n 1 := by
  rw [AlgEquiv.symm_apply_eq, intEquivIntegralForm_dp_at_one]

section RatAlgebra

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The algebra map `Γ_R(R) → R[X]` with `γₙ ↦ Xⁿ / n!`, the forward map of `polynomialEquiv`. -/
private def toPolynomial : DividedPowerAlgebra R R →ₐ[R] R[X] :=
  liftRankOne (fun n ↦ dividedPower n (X : R[X])) (dividedPower_zero _)
    fun m n ↦ mul_dividedPower m n _

private theorem toPolynomial_dp (n : ℕ) (r : R) :
    toPolynomial R (dp R n r) = r ^ n • dividedPower n (X : R[X]) :=
  liftRankOne_dp _ _ _ n r

/-- Evaluation at `γ₁` sends `Xⁿ / n!` to `γₙ`: it sends `Xⁿ` to `γ₁ⁿ = n! • γₙ`, and `n!` is
invertible in `ℚ`. -/
@[simp]
theorem aeval_dp_one_at_one_dividedPower_X (n : ℕ) :
    aeval (dp R 1 (1 : R)) (dividedPower n (X : R[X])) = dp R n 1 := by
  have h : dp R 1 (1 : R) ^ n = n.factorial • dp R n 1 := by
    rw [← natFactorial_mul_dp_eq, nsmul_eq_mul]
  simp [dividedPower_def, map_rat_smul, h, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    Nat.factorial_ne_zero]

/-- Over a `ℚ`-algebra the rank-one divided power algebra is the polynomial ring, with `γₙ`
going to `Xⁿ / n!`. The inverse is evaluation at `γ₁`. -/
def polynomialEquiv : DividedPowerAlgebra R R ≃ₐ[R] R[X] :=
  .ofAlgHom (toPolynomial R) (aeval (dp R 1 (1 : R)))
    (Polynomial.algHom_ext (by simp [toPolynomial_dp]))
    (algHom_ext_dp_at_one fun n ↦ by simp [toPolynomial_dp])

@[simp]
theorem polynomialEquiv_dp (n : ℕ) (r : R) :
    polynomialEquiv R (dp R n r) = r ^ n • dividedPower n (X : R[X]) := by
  simp [polynomialEquiv, toPolynomial_dp]

theorem polynomialEquiv_dp_at_one (n : ℕ) :
    polynomialEquiv R (dp R n (1 : R)) = dividedPower n (X : R[X]) := by
  simp

@[simp]
theorem polynomialEquiv_symm_apply (p : R[X]) :
    (polynomialEquiv R).symm p = aeval (dp R 1 (1 : R)) p := by
  simp [polynomialEquiv, AlgEquiv.ofAlgHom_symm]

end RatAlgebra

end DividedPowerAlgebra
