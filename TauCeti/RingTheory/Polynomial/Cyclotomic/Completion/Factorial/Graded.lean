/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Ideal

/-!
# The graded pieces of the factorial filtration

Let `H_{R,N} = TauCeti.CycloCompletion.factorialIdeal R N` be the factorial filtration of the full
cyclotomic completion `R[q]^{ℕ_{>0}}`, the kernel of its projection to `R[q]/(P_{N-1})`, where
`P_{N-1} = (1 - q) ⋯ (1 - q ^ (N - 1))`. Its graded piece `H_{R,N} / H_{R,N+1}` is the subquotient
`Submodule.Subquotient (factorialIdeal R N) (factorialIdeal R (N + 1))`, the quotient of `H_{R,N}`
by its elements that lie in `H_{R,N+1}`. It is a module over the completion, and over `R` by
restricting scalars.

Multiplication by `P_{N-1}` maps `R[q]` onto this graded piece: `H_{R,N}` is the principal ideal of
`P_{N-1}`, and every element of the completion agrees with a polynomial modulo `H_{R,N+1}`. As
`P_N = P_{N-1} (1 - q ^ N)` and `P_{N-1}` is a nonzerodivisor of `R[q]`, a polynomial `g` goes to
zero exactly when `1 - q ^ N` divides it. For `N ≠ 0` this gives the `R`-linear equivalence

`R[q]/(1 - q ^ N) ≃ H_{R,N} / H_{R,N+1}`, `[g] ↦ [P_{N-1} g]`.

The quotient `R[q]/(1 - q ^ N)` is written with the monic generator `q ^ N - 1` of the same ideal,
as `AdjoinRoot (X ^ N - 1)`. It is free of rank `N`, so the graded piece has rank `N` over a
nontrivial ring.

## Main definitions

* `TauCeti.CycloCompletion.factorialGradedMap R N`: the `R`-linear map `g ↦ [P_{N-1} g]` from
  `R[q]` to `H_{R,N} / H_{R,N+1}`.
* `TauCeti.CycloCompletion.factorialGradedEquiv R N`: the factorial graded equivalence
  `R[q]/(1 - q ^ N) ≃ₗ[R] H_{R,N} / H_{R,N+1}`, for `N ≠ 0`.

## Main results

* `TauCeti.CycloCompletion.factorialGradedMap_apply`: the definition unfolded.
* `TauCeti.CycloCompletion.factorialGradedMap_surjective`: every class of `H_{R,N} / H_{R,N+1}`
  is that of `P_{N-1} g` for a polynomial `g`.
* `TauCeti.CycloCompletion.ker_factorialGradedMap`: for `N ≠ 0`, the kernel is the ideal of
  `q ^ N - 1`.
* `TauCeti.CycloCompletion.factorialGradedEquiv_mk`: the equivalence sends the class of `g` to the
  class of `P_{N-1} g`, and `TauCeti.CycloCompletion.factorialGradedEquiv_symm_mk` is its inverse.
* `TauCeti.CycloCompletion.finrank_factorialGraded`: over a nontrivial ring the graded piece has
  rank `N`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, (308)–(309), p. 61.
-/

public section

open Polynomial

namespace TauCeti.CycloCompletion

variable {R : Type*} [CommRing R]

variable (R) in
/-- Multiplication by `P_{N-1}`, followed by the class in `H_{R,N} / H_{R,N+1}`, as an `R`-linear
map from `R[q]`. -/
noncomputable def factorialGradedMap (N : ℕ) :
    R[X] →ₗ[R] (factorialIdeal R N).Subquotient (factorialIdeal R (N + 1)) :=
  ((Submodule.mkQ _).restrictScalars R).comp
    ({ toFun g := ⟨fromPoly R {n | 0 < n} (factorialPoly R (N - 1) * g),
         fromPoly_mem_factorialIdeal_iff.2 (dvd_mul_right _ _)⟩
       map_add' g h := by ext; simp [mul_add]
       map_smul' r g := by ext; simp } : R[X] →ₗ[R] factorialIdeal R N)

theorem factorialGradedMap_apply (N : ℕ) (g : R[X]) :
    factorialGradedMap R N g = Submodule.Quotient.mk ⟨fromPoly R {n | 0 < n}
      (factorialPoly R (N - 1) * g), fromPoly_mem_factorialIdeal_iff.2 (dvd_mul_right _ _)⟩ := by
  simp only [factorialGradedMap, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    Submodule.mkQ_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Every class of `H_{R,N} / H_{R,N+1}` is that of `P_{N-1} g` for a polynomial `g`: write the
element as `h P_{N-1}` and take `g` congruent to `h` modulo `H_{R,N+1}`. -/
theorem factorialGradedMap_surjective (N : ℕ) : Function.Surjective (factorialGradedMap R N) := by
  intro y
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hx' := hx
  rw [factorialIdeal_eq_span, Ideal.mem_span_singleton'] at hx'
  obtain ⟨h, rfl⟩ := hx'
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective
    (quotientFactorialIdealAlgEquiv R (N + 1) (Ideal.Quotient.mk _ h))
  refine ⟨g, ?_⟩
  have hgh : fromPoly R {n | 0 < n} g - h ∈ factorialIdeal R (N + 1) :=
    Ideal.Quotient.eq.1 ((quotientFactorialIdealAlgEquiv R (N + 1)).injective
      (by rw [quotientFactorialIdealAlgEquiv_mk_fromPoly, hg]))
  have := Ideal.mul_mem_left _ (fromPoly R {n | 0 < n} (factorialPoly R (N - 1))) hgh
  rw [factorialGradedMap_apply, Submodule.Subquotient.mk_eq_mk_iff]
  simpa [map_mul, mul_sub, mul_comm] using this

/-- For `N ≠ 0`, the class of `P_{N-1} g` vanishes exactly when `q ^ N - 1` divides `g`, as
`P_N = P_{N-1} (1 - q ^ N)` and `P_{N-1}` is a nonzerodivisor. -/
theorem ker_factorialGradedMap {N : ℕ} [NeZero N] :
    LinearMap.ker (factorialGradedMap R N) = (Ideal.span {X ^ N - 1}).restrictScalars R := by
  ext g
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
  simp only [LinearMap.mem_ker, factorialGradedMap_apply, Submodule.Subquotient.mk_eq_zero_iff,
    fromPoly_mem_factorialIdeal_iff, Nat.add_sub_cancel, Submodule.restrictScalars_mem,
    Ideal.mem_span_singleton]
  -- `P_{n+1} = P_n (1 - q ^ (n + 1))`, and `P_n` cancels, as it is not a zero divisor.
  rw [factorialPoly_succ, (isRegular_factorialPoly n).left.dvd_cancel_left, ← neg_sub, neg_dvd]

variable (R) in
/-- **The factorial graded equivalence.** For `N ≠ 0`, multiplication by `P_{N-1}` induces an
`R`-linear equivalence `R[q]/(1 - q ^ N) ≃ H_{R,N} / H_{R,N+1}`, sending the class of `g` to the
class of `P_{N-1} g`. The source is written with the monic generator `q ^ N - 1` of the ideal. -/
noncomputable def factorialGradedEquiv (N : ℕ) [NeZero N] :
    AdjoinRoot (X ^ N - 1 : R[X]) ≃ₗ[R]
      (factorialIdeal R N).Subquotient (factorialIdeal R (N + 1)) :=
  (Submodule.Quotient.restrictScalarsEquiv R (Ideal.span {X ^ N - 1} : Ideal R[X])).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_factorialGradedMap (R := R) (N := N)).symm ≪≫ₗ
    (factorialGradedMap R N).quotKerEquivOfSurjective (factorialGradedMap_surjective N)

/-- The factorial graded equivalence sends the class of `g` to the class of `P_{N-1} g`. -/
@[simp]
theorem factorialGradedEquiv_mk {N : ℕ} [NeZero N] (g : R[X]) :
    factorialGradedEquiv R N (AdjoinRoot.mk _ g) = factorialGradedMap R N g :=
  -- This holds by definition. `AdjoinRoot.mk` is the quotient map `Submodule.Quotient.mk` of
  -- `(q ^ N - 1)`, and each of the three equivalences sends a class to the class of its image:
  -- `Submodule.Quotient.restrictScalarsEquiv_symm_mk`, `Submodule.quotEquivOfEq_mk` and
  -- `LinearMap.quotKerEquivOfSurjective_apply_mk`, all proved by `rfl`. They cannot be rewritten
  -- with here: the composite is typed at `AdjoinRoot (X ^ N - 1)` and its first step at
  -- `R[X] ⧸ (X ^ N - 1)`, which agree only after unfolding `AdjoinRoot`. Mathlib proves
  -- `AdjoinRoot.modByMonicHom_mk` by `rfl` for the same reason.
  (rfl)

/-- The inverse of the factorial graded equivalence sends the class of `P_{N-1} g` to the class
of `g`. -/
@[simp]
theorem factorialGradedEquiv_symm_mk {N : ℕ} [NeZero N] (g : R[X]) :
    (factorialGradedEquiv R N).symm (factorialGradedMap R N g) = AdjoinRoot.mk _ g :=
  (LinearEquiv.symm_apply_eq _).2 (factorialGradedEquiv_mk g).symm

/-- **The factorial graded pieces have rank `N`.** Over a nontrivial ring, `H_{R,N} / H_{R,N+1}`
has rank `N`, the rank of `R[q]/(q ^ N - 1)`. -/
theorem finrank_factorialGraded [Nontrivial R] (N : ℕ) :
    Module.finrank R ((factorialIdeal R N).Subquotient (factorialIdeal R (N + 1))) = N := by
  rcases eq_or_ne N 0 with rfl | hN
  · -- `H_{R,1}` is the whole ring, so the graded piece at `0` is zero.
    have : Subsingleton ((factorialIdeal R 0).Subquotient (factorialIdeal R (0 + 1))) :=
      Submodule.Subquotient.subsingleton_iff.2 <| by
        rw [zero_add, factorialIdeal_one]
        exact le_top
    exact Module.finrank_zero_of_subsingleton
  have : NeZero N := ⟨hN⟩
  -- `R[q]/(q ^ N - 1)` has the power basis `1, q, …, q ^ (N - 1)`.
  have hrank : Module.finrank R (AdjoinRoot (X ^ N - 1 : R[X])) = N := by
    rw [(AdjoinRoot.powerBasis' (monic_X_pow_sub_one hN)).finrank, AdjoinRoot.powerBasis'_dim,
      ← C_1, natDegree_X_pow_sub_C]
  exact (factorialGradedEquiv R N).finrank_eq.symm.trans hrank

end TauCeti.CycloCompletion
