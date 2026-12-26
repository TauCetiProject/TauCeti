/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import TauCeti.LinearAlgebra.FreeAlgebra.TotalDegree
import TauCeti.Data.Fin.Basic

/-!
# Multilinear polynomials

For a family `α : Equiv.Perm (Fin d) → R` of coefficients in a commutative semiring `R`, the
*multilinear polynomial* with coefficients `α` is the noncommutative polynomial
`∑_σ α(σ) x_{σ 0} ... x_{σ (d-1)}`
in the letters `x_0, ..., x_{d-1}`, the sum over all permutations `σ` of `Fin d`
(`TauCeti.multilinearPolynomial`). Each of its words contains each letter exactly once.

## Main definitions

* `TauCeti.multilinearPolynomial`: the multilinear polynomial with coefficient family `α`.

## Main statements

* `TauCeti.lift_multilinearPolynomial`: the evaluation at `x : Fin d → A` in an `R`-algebra `A`
  is the sum `∑_σ α(σ) x_{σ 0} ... x_{σ (d-1)}` computed in `A`.
* `TauCeti.lift_multilinearPolynomial_eq_sum_domDomCongr`: this evaluation is the `R`-multilinear
  map `∑_σ α(σ) • (a ↦ a_{σ 0} ... a_{σ (d-1)})`.
* `TauCeti.multilinearPolynomial_eq_linearCombination`: the multilinear polynomial is the linear
  combination of the words `x_{σ 0} ... x_{σ (d-1)}` with weights `α`, so it is `R`-linear in `α`
  (`TauCeti.multilinearPolynomial_zero`, `TauCeti.multilinearPolynomial_add`,
  `TauCeti.multilinearPolynomial_smul`).
* `TauCeti.multilinearPolynomial_fin_zero`: for `d = 0` the multilinear polynomial is the
  constant `α(1)`. The case `d = 2` is `TauCeti.multilinearPolynomial_fin_two`.
* `TauCeti.basisFreeMonoid_repr_multilinearPolynomial`: the coefficient of the word
  `x_{σ 0} ... x_{σ (d-1)}` in `multilinearPolynomial α` is `α(σ)`, so the multilinear polynomial
  is injective in `α` (`TauCeti.multilinearPolynomial_injective`,
  `TauCeti.multilinearPolynomial_eq_zero_iff`).
* `TauCeti.totalDegree_multilinearPolynomial`: a nonzero multilinear polynomial in `d` letters has
  total degree `d`.

## References

* R. Bezrukavnikov, *18.706 Noncommutative Algebra*, lecture notes, MIT OpenCourseWare, Spring
  2023, Lecture 22.
-/

public section

open Equiv FreeAlgebra

namespace TauCeti

section CommSemiring

variable {R : Type*} [CommSemiring R] {d : ℕ}

/-- The *multilinear polynomial* `∑_σ α(σ) x_{σ 0} ... x_{σ (d-1)}` with coefficient family `α`
in the free algebra on `d` letters over `R`, the sum over all permutations `σ` of `Fin d`. -/
noncomputable def multilinearPolynomial (α : Perm (Fin d) → R) : FreeAlgebra R (Fin d) :=
  ∑ σ : Perm (Fin d), α σ • (List.ofFn fun i => ι R (σ i)).prod

/-- Unfolding `TauCeti.multilinearPolynomial`. -/
theorem multilinearPolynomial_def (α : Perm (Fin d) → R) :
    multilinearPolynomial α = ∑ σ : Perm (Fin d), α σ • (List.ofFn fun i => ι R (σ i)).prod :=
  (rfl)

/-- The multilinear polynomial with coefficient family `α` is the linear combination of the words
`x_{σ 0} ... x_{σ (d-1)}` with weights `α`. In particular it is `R`-linear in `α`. -/
theorem multilinearPolynomial_eq_linearCombination (α : Perm (Fin d) → R) :
    multilinearPolynomial α =
      Fintype.linearCombination R (fun σ : Perm (Fin d) => (List.ofFn fun i => ι R (σ i)).prod)
        α := by
  rw [multilinearPolynomial_def, Fintype.linearCombination_apply]

/-- The multilinear polynomial with the zero coefficient family is `0`. -/
@[simp]
theorem multilinearPolynomial_zero : multilinearPolynomial (0 : Perm (Fin d) → R) = 0 := by
  simp [multilinearPolynomial_eq_linearCombination]

/-- The multilinear polynomial is additive in the coefficient family. -/
@[simp]
theorem multilinearPolynomial_add (α β : Perm (Fin d) → R) :
    multilinearPolynomial (α + β) = multilinearPolynomial α + multilinearPolynomial β := by
  simp [multilinearPolynomial_eq_linearCombination]

/-- The multilinear polynomial commutes with scalar multiplication of the coefficient family. -/
@[simp]
theorem multilinearPolynomial_smul (c : R) (α : Perm (Fin d) → R) :
    multilinearPolynomial (c • α) = c • multilinearPolynomial α := by
  simp [multilinearPolynomial_eq_linearCombination]

/-- The multilinear polynomial in no letters is the constant `α 1`. -/
@[simp]
theorem multilinearPolynomial_fin_zero (α : Perm (Fin 0) → R) :
    multilinearPolynomial α = algebraMap R (FreeAlgebra R (Fin 0)) (α 1) := by
  rw [multilinearPolynomial_def, Fintype.sum_subsingleton _ 1, List.ofFn_zero, List.prod_nil,
    Algebra.algebraMap_eq_smul_one]

/-- The multilinear polynomial in two letters is `α(1) x₀ x₁ + α(τ) x₁ x₀`, where `τ` is the
transposition of `0` and `1`. -/
theorem multilinearPolynomial_fin_two (α : Perm (Fin 2) → R) :
    multilinearPolynomial α = α 1 • (ι R 0 * ι R 1) + α (swap 0 1) • (ι R 1 * ι R 0) := by
  rw [multilinearPolynomial_def, Equiv.Perm.univ_fin_two, Finset.sum_pair (by decide)]
  simp

/-- The coefficient of the word `x_{σ 0} ... x_{σ (d-1)}` in the multilinear polynomial with
coefficient family `α` is `α σ`. -/
theorem basisFreeMonoid_repr_multilinearPolynomial (α : Perm (Fin d) → R) (σ : Perm (Fin d)) :
    (basisFreeMonoid R (Fin d)).repr (multilinearPolynomial α) (FreeMonoid.ofList (List.ofFn σ)) =
      α σ := by
  have hw (τ : Perm (Fin d)) : (List.ofFn fun i => ι R (τ i)).prod =
      basisFreeMonoid R (Fin d) (FreeMonoid.ofList (List.ofFn τ)) := by
    rw [basisFreeMonoid_apply, FreeMonoid.toList_ofList, List.map_ofFn, Function.comp_def]
  classical
  simp only [multilinearPolynomial_def, hw, map_sum, map_smul, Module.Basis.repr_self]
  simp [Finsupp.single_apply]

/-- The multilinear polynomial determines its coefficient family. -/
theorem multilinearPolynomial_injective :
    Function.Injective (multilinearPolynomial : (Perm (Fin d) → R) → FreeAlgebra R (Fin d)) :=
  fun α β h => funext fun σ => by
    rw [← basisFreeMonoid_repr_multilinearPolynomial α σ, h,
      basisFreeMonoid_repr_multilinearPolynomial]

/-- The multilinear polynomial vanishes exactly when its coefficient family vanishes. -/
@[simp]
theorem multilinearPolynomial_eq_zero_iff {α : Perm (Fin d) → R} :
    multilinearPolynomial α = 0 ↔ α = 0 :=
  multilinearPolynomial_injective.eq_iff' multilinearPolynomial_zero

/-- A nonzero multilinear polynomial in `d` letters has total degree `d`. -/
@[simp]
theorem totalDegree_multilinearPolynomial {α : Perm (Fin d) → R} (hα : α ≠ 0) :
    (multilinearPolynomial α).totalDegree = d := by
  obtain ⟨σ, hσ⟩ := Function.ne_iff.1 hα
  have hle : (multilinearPolynomial α).totalDegree ≤ d := by
    rw [multilinearPolynomial_def]
    refine totalDegree_finsetSum_le fun τ _ => ?_
    by_cases hτ : α τ = 0
    · simp [hτ]
    · simpa [List.map_ofFn, Function.comp_def] using
        (totalDegree_smul_prod_map_ι hτ (List.ofFn τ)).le
  refine le_antisymm hle ?_
  simpa using le_totalDegree
    ((basisFreeMonoid_repr_multilinearPolynomial α σ).trans_ne hσ)

variable {A : Type*} [Semiring A] [Algebra R A]

/-- The evaluation of the multilinear polynomial with coefficient family `α` at `x` is the sum
`∑_σ α(σ) x_{σ 0} ... x_{σ (d-1)}` computed in `A`. -/
theorem lift_multilinearPolynomial (α : Perm (Fin d) → R) (x : Fin d → A) :
    lift R x (multilinearPolynomial α) =
      ∑ σ : Perm (Fin d), α σ • (List.ofFn fun i => x (σ i)).prod := by
  simp [multilinearPolynomial_def, map_list_prod, List.map_ofFn, Function.comp_def]

variable (A) in
/-- The evaluation `x ↦ lift R x (multilinearPolynomial α)` in `A` is the `R`-multilinear map
`∑_σ α(σ) • (a ↦ a_{σ 0} ... a_{σ (d-1)})`. -/
theorem lift_multilinearPolynomial_eq_sum_domDomCongr (α : Perm (Fin d) → R) :
    (fun x : Fin d → A => lift R x (multilinearPolynomial α)) =
      ⇑(∑ σ : Perm (Fin d), α σ • (MultilinearMap.mkPiAlgebraFin R d A).domDomCongr σ) := by
  ext x
  simp [lift_multilinearPolynomial]

end CommSemiring

end TauCeti
