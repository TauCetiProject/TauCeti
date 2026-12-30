/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Localization.IntegerMultiple

/-!
# Polynomials and localizations away from an element

Let `p` be a polynomial over a commutative semiring `R` and `S` a localization of `R[X]` away from
`p`. For an `R`-algebra `B`, an `R`-algebra map `S →ₐ[R] B` is determined by the image `b` of `X`,
which can be any element of `B` at which the value of `p` is a unit
(`IsLocalization.Away.polynomialAlgHomEquiv`). For commutative `B` this says, in the language of
points, that the `B`-points of the basic open `D(p)` of the affine line over `R` are the `b : B`
with `p(b)` a unit.

When `p` is monic, the composite `R → R[X] → S` is injective
(`IsLocalization.Away.algebraMap_injective_of_monic`).

For polynomials over a localization `B` of `A` away from `a`: if `p : B[X]` has no constant term,
then for every `m` the value `p(aᵏ)` comes from an element of `aᵐ A` for all large `k`
(`IsLocalization.Away.eventually_exists_algebraMap_eq_eval_pow`).
-/

public section

open Polynomial

namespace IsLocalization.Away

variable {R : Type*} [CommSemiring R] (p : R[X]) (S : Type*) [CommSemiring S] [Algebra R S]
  [Algebra R[X] S] [IsScalarTower R R[X] S] [IsLocalization.Away p S]
  (B : Type*) [Semiring B] [Algebra R B]

/-- **Algebra maps out of `R[X][1/p]` are the elements at which `p` is a unit.** For a localization
`S` of `R[X]` away from `p`, an `R`-algebra map `S →ₐ[R] B` is determined by the image of `X`, which
can be any `b : B` with `p(b)` a unit. The target need not be commutative. -/
noncomputable def polynomialAlgHomEquiv : (S →ₐ[R] B) ≃ {b : B // IsUnit (aeval b p)} :=
  (algHomEquiv p).trans <| ((aevalEquiv R B).subtypeEquiv fun b ↦ by rw [aevalEquiv_apply]).symm

variable {p S B}

/-- `polynomialAlgHomEquiv` sends an algebra map to the image of `X`. -/
@[simp]
theorem coe_polynomialAlgHomEquiv_apply (φ : S →ₐ[R] B) :
    (polynomialAlgHomEquiv p S B φ : B) = φ (algebraMap R[X] S X) := by
  simp [polynomialAlgHomEquiv]

/-- The algebra map attached to `b` sends the image of a polynomial `q` to `q(b)`. -/
@[simp]
theorem polynomialAlgHomEquiv_symm_apply_algebraMap (b : {b : B // IsUnit (aeval b p)})
    (q : R[X]) :
    (polynomialAlgHomEquiv p S B).symm b (algebraMap R[X] S q) = aeval (b : B) q := by
  simp [polynomialAlgHomEquiv, aevalEquiv_apply]

section Monic

variable {R : Type*} [CommSemiring R] {p : R[X]} (S : Type*) [CommSemiring S] [Algebra R S]
  [Algebra R[X] S] [IsScalarTower R R[X] S] [IsLocalization.Away p S]

/-- **The coefficient ring injects into `R[X][1/p]` for monic `p`.** For a monic
`p : R[X]` and a localization `S` of `R[X]` away from `p`, the map `R → S` is injective. -/
theorem algebraMap_injective_of_monic (hp : p.Monic) : Function.Injective (algebraMap R S) := by
  intro a b h
  rw [IsScalarTower.algebraMap_apply R R[X] S, IsScalarTower.algebraMap_apply R R[X] S,
    IsLocalization.eq_iff_exists (Submonoid.powers p) S] at h
  -- `p ^ n * C a = p ^ n * C b`; compare the coefficients in the degree of the monic `p ^ n`.
  obtain ⟨⟨_, n, rfl⟩, h⟩ := h
  simpa [Polynomial.algebraMap_eq, coeff_mul_C, (hp.pow n).coeff_natDegree] using
    congr_arg (·.coeff (p ^ n).natDegree) h

end Monic

/-- **Values of a polynomial without constant term at high powers of `a`.** Let `B` be a
localization of `A` away from `a`, and `p` a polynomial over `B` without constant term. For every
`m`, the value `p(aᵏ)` is the image of an element of `aᵐ A` for all large `k`. -/
theorem eventually_exists_algebraMap_eq_eval_pow {A B : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra A B] {a : A} [IsLocalization.Away a B] {p : B[X]} (hp : p.coeff 0 = 0) (m : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ c ∈ Ideal.span {a} ^ m,
      algebraMap A B c = p.eval (algebraMap A B a ^ k) := by
  -- Write `p = X * p.divX` and clear the denominator `a ^ N` of `p.divX`.
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := TauCeti.IsLocalization.exists_polynomial_map_eq_smul
    (Submonoid.powers a) fun _ : Unit ↦ p.divX
  obtain ⟨q, hq⟩ := hN ()
  filter_upwards [Filter.eventually_ge_atTop (m + N)] with k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨a ^ m * (a ^ j * q.eval (a ^ (m + N + j))), Ideal.mul_mem_right _ _
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self a) m), ?_⟩
  set b := algebraMap A B a with hb
  have hqb : algebraMap A B (q.eval (a ^ (m + N + j))) =
      b ^ N * p.divX.eval (b ^ (m + N + j)) := by
    rw [← eval_map_apply, hq, map_pow]
    simp [Algebra.smul_def, hb]
  calc algebraMap A B (a ^ m * (a ^ j * q.eval (a ^ (m + N + j))))
      = b ^ (m + N + j) * p.divX.eval (b ^ (m + N + j)) := by
        rw [map_mul, map_mul, map_pow, map_pow, hqb]
        ring
    _ = p.eval (b ^ (m + N + j)) := by
        conv_rhs => rw [← X_mul_divX_add p, hp]
        simp

end IsLocalization.Away
