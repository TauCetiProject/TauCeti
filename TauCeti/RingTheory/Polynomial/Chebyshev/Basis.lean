/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.Algebra.Polynomial.Sequence

/-!
# The Chebyshev polynomials as a basis

This file packages the Chebyshev polynomials of the first kind as a basis of `R[X]` when `R` is an
integral domain in which `2` is invertible. Mathlib
already proves that `T R n` has degree `n`, records its leading coefficient, and bundles the
family as `Polynomial.Chebyshev.chebyshevTSequence`.  Its generic polynomial-sequence API then
gives a basis whenever all leading coefficients are units.

The rescaled Chebyshev polynomial of the second kind `S R n` is monic of degree `n` for every
natural number `n`. So these polynomials are a basis of `R[X]` for every commutative ring `R`.

If an `R`-algebra `A` has a basis `b 0 = 1, b 1, b 2, …` with `b (n + 1) * b 1 = b n + b (n + 2)`,
then `A` is the polynomial ring in `b 1`, and `b n` corresponds to `S R n`. The algebra `A` is not
assumed to be commutative. Such bases come from the Clebsch–Gordan rule for tensoring with a
two-dimensional representation.

## Main declarations

* `Polynomial.Chebyshev.chebyshevTBasis`: the basis `n ↦ T R n` of `R[X]`;
* `Polynomial.Chebyshev.monic_S_natCast`, `Polynomial.Chebyshev.degree_S_natCast`: the polynomial
  `S R n` is monic of degree `n`;
* `Polynomial.Chebyshev.chebyshevSBasis`: the basis `n ↦ S R n` of `R[X]`;
* `Polynomial.Chebyshev.aeval_S_natCast_of_mul_eq_add`: a sequence in an algebra with the recursion
  above consists of the values of the polynomials `S R n`;
* `Polynomial.Chebyshev.algEquivOfBasis`: the isomorphism from `R[X]` to an algebra with a basis
  which satisfies the recursion.
-/

public section

namespace Polynomial.Chebyshev

section FirstKind

variable {R : Type*} [CommRing R] [IsDomain R] [Invertible (2 : R)]

/-- The leading coefficient of every Chebyshev polynomial of the first kind over `R` is a unit. -/
private lemma isUnit_leadingCoeff_T (n : ℕ) : IsUnit (T R n).leadingCoeff := by
  rw [leadingCoeff_T]
  exact (isUnit_of_invertible (2 : R)).pow _

/-- The Chebyshev polynomials of the first kind, indexed by their nonnegative degree, form a
basis of `R[X]`. -/
noncomputable def chebyshevTBasis : Module.Basis ℕ R R[X] :=
  (chebyshevTSequence R).basis isUnit_leadingCoeff_T

/-- The `n`th vector of the Chebyshev basis is `T R n`. -/
@[simp]
lemma chebyshevTBasis_apply (n : ℕ) : chebyshevTBasis n = T R n :=
  Polynomial.Sequence.basis_eq_self _ _ n

end FirstKind

section SecondKind

variable (R : Type*) [CommRing R]

private theorem isMonicOfDegree_S [Nontrivial R] (n : ℕ) : IsMonicOfDegree (S R n) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using isMonicOfDegree_X R
  | more n h0 h1 =>
    push_cast at h1 ⊢
    rw [S_add_two]
    have h : IsMonicOfDegree (X * S R (n + 1)) (n + 2) := by
      simpa only [add_comm 1, add_assoc, one_add_one_eq_two] using (isMonicOfDegree_X R).mul h1
    exact h.sub (by rw [h0.natDegree_eq]; omega)

/-- The polynomial `S R n` is monic for every natural number `n`. -/
@[simp]
theorem monic_S_natCast (n : ℕ) : (S R n).Monic := by
  nontriviality R
  exact (isMonicOfDegree_S R n).monic

/-- The polynomial `S R n` has degree `n` for every natural number `n`. -/
@[simp]
theorem natDegree_S_natCast [Nontrivial R] (n : ℕ) : (S R n).natDegree = n :=
  (isMonicOfDegree_S R n).natDegree_eq

/-- The polynomial `S R n` has degree `n` for every natural number `n`. -/
@[simp]
theorem degree_S_natCast [Nontrivial R] (n : ℕ) : (S R n).degree = n := by
  rw [degree_eq_natDegree (monic_S_natCast R n).ne_zero, natDegree_S_natCast]

/-- The rescaled Chebyshev polynomials of the second kind, as a polynomial sequence. -/
private noncomputable def sequenceS [Nontrivial R] : Sequence R where
  elems' n := S R n
  degree_eq' n := degree_S_natCast R n

private theorem isUnit_leadingCoeff_sequenceS [Nontrivial R] (n : ℕ) :
    IsUnit (sequenceS R n).leadingCoeff :=
  (monic_S_natCast R n).leadingCoeff ▸ isUnit_one

private theorem linearIndependent_S : LinearIndependent R fun n : ℕ ↦ S R n := by
  cases subsingleton_or_nontrivial R
  · exact linearIndependent_of_subsingleton
  · exact (sequenceS R).linearIndependent_of_isRightRegular_leadingCoeff fun n ↦
      (isUnit_leadingCoeff_sequenceS R n).isRegular.right

private theorem top_le_span_S : ⊤ ≤ Submodule.span R (Set.range fun n : ℕ ↦ S R n) := by
  cases subsingleton_or_nontrivial R
  · exact fun x _ ↦ Subsingleton.elim 0 x ▸ zero_mem _
  · exact ((sequenceS R).span (isUnit_leadingCoeff_sequenceS R)).ge

/-- The rescaled Chebyshev polynomials of the second kind, indexed by their nonnegative degree, form
a basis of `R[X]` over every commutative ring `R`. -/
noncomputable def chebyshevSBasis : Module.Basis ℕ R R[X] :=
  .mk (linearIndependent_S R) (top_le_span_S R)

/-- The `n`th vector of the basis is `S R n`. -/
@[simp]
theorem chebyshevSBasis_apply (n : ℕ) : chebyshevSBasis R n = S R n :=
  Module.Basis.mk_apply _ _ n

end SecondKind

section Recursion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- A sequence `f` in an algebra with `f 0 = 1` and `f (n + 1) * f 1 = f n + f (n + 2)` consists of
the values of the polynomials `S R n` at `f 1`. -/
theorem aeval_S_natCast_of_mul_eq_add {f : ℕ → A} (h0 : f 0 = 1)
    (h : ∀ n, f (n + 1) * f 1 = f n + f (n + 2)) (n : ℕ) : aeval (f 1) (S R n) = f n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [Nat.cast_zero, S_zero, map_one, h0]
  | one => rw [Nat.cast_one, S_one, aeval_X]
  | more n ih0 ih1 =>
    push_cast at ih1 ⊢
    rw [S_add_two, X_mul, map_sub, map_mul, aeval_X, ih0, ih1, h, add_sub_cancel_left]

variable (b : Module.Basis ℕ R A) (h0 : b 0 = 1) (h : ∀ n, b (n + 1) * b 1 = b n + b (n + 2))

include h0 h in
private theorem aeval_bijective_of_basis : Function.Bijective (aeval (R := R) (b 1)) := by
  let e := (chebyshevSBasis R).equiv b (Equiv.refl ℕ)
  have he : (aeval (R := R) (b 1)).toLinearMap = e.toLinearMap :=
    (chebyshevSBasis R).ext fun n ↦ by
      rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Equiv.refl_apply,
        chebyshevSBasis_apply, AlgHom.toLinearMap_apply, aeval_S_natCast_of_mul_eq_add h0 h]
  have he' : ⇑(aeval (R := R) (b 1)) = e :=
    funext fun p ↦ (AlgHom.toLinearMap_apply _ p).symm.trans (LinearMap.congr_fun he p)
  exact he' ▸ e.bijective

/-- **An algebra with a basis which satisfies the Clebsch–Gordan recursion is a polynomial ring.**
Let `b` be a basis of an `R`-algebra `A` with `b 0 = 1` and `b (n + 1) * b 1 = b n + b (n + 2)` for
all `n`. This is the isomorphism from `R[X]` to `A` which sends `X` to `b 1`; it sends `S R n` to
`b n`. -/
noncomputable def algEquivOfBasis : R[X] ≃ₐ[R] A :=
  .ofBijective (aeval (b 1)) (aeval_bijective_of_basis b h0 h)

/-- The isomorphism evaluates a polynomial at `b 1`. -/
@[simp]
theorem algEquivOfBasis_apply (p : R[X]) : algEquivOfBasis b h0 h p = aeval (b 1) p :=
  AlgEquiv.ofBijective_apply _ _ p

/-- The basis vector `b n` corresponds to the polynomial `S R n`. -/
@[simp]
theorem algEquivOfBasis_symm_apply_basis (n : ℕ) :
    (algEquivOfBasis b h0 h).symm (b n) = S R n :=
  (AlgEquiv.symm_apply_eq _).mpr <| by
    rw [algEquivOfBasis_apply, aeval_S_natCast_of_mul_eq_add h0 h]

end Recursion

end Polynomial.Chebyshev
