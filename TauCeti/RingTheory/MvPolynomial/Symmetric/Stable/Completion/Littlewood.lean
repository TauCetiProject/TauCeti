/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Completion.Plethysm
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Littlewood

/-!
# Littlewood's identities as plethystic exponentials

Let `A` be a commutative ring with a pre-λ structure in which `1` is a line element, for instance
`ℤ` with its binomial structure. For an element `g` of the completion `Λ̂_A` without term of degree
`0`, let `Ω[g] = Σₙ hₙ[g]` be its plethystic exponential
(`TauCeti.CompletedSymmetricFunction.plethysticExp`). In `Λ̂_A`, Littlewood's identities read:

* `Ω[e₂] = Σ_μ s_μ`, the sum over the partitions `μ` whose diagram has all its columns of even
  length;
* `Ω[h₂] = Σ_μ s_μ`, the sum over the partitions `μ` all of whose parts are even;
* `Σ_λ s_λ = Ω · Ω[e₂] = (Σₙ eₙ) · Ω[h₂]`, the sum over all partitions `λ`.

As `e₂` and `h₂` are homogeneous of degree `2`, the term of degree `m` of `Ω[e₂]` is `h_(m/2)[e₂]`
for even `m` and vanishes for odd `m`
(`TauCeti.CompletedSymmetricFunction.coeff_plethysticExp_toGradedCompletion_of_mem`), and likewise
for `h₂`. The first two identities are therefore their parts of each degree,
`TauCeti.SymmetricFunction.sum_forall_even_colLen_of_stableSchur_eq_ite` and
`TauCeti.SymmetricFunction.sum_forall_even_rowLen_of_stableSchur_eq_ite`. The third follows from the
first two and the Pieri rule, in the form
`TauCeti.CompletedSymmetricFunction.mk_sum_stableSchur_eq_hsymmSum_mul_mk_sum_forall_even_colLen`
and
`TauCeti.CompletedSymmetricFunction.mk_sum_stableSchur_eq_esymmSum_mul_mk_sum_forall_even_rowLen`.
In `d` variables, `Ω[e₂]` and `Ω[h₂]` are the inverses of `∏_(i<j) (1 - xᵢ xⱼ)` and
`∏_(i≤j) (1 - xᵢ xⱼ)`.

## Main results

* `TauCeti.CompletedSymmetricFunction.plethysticExp_stableEsymm_two`: `Ω[e₂]` is the sum of the
  Schur functions of the diagrams with all columns of even length.
* `TauCeti.CompletedSymmetricFunction.plethysticExp_stableHsymm_two`: `Ω[h₂]` is the sum of the
  Schur functions of the diagrams with all rows of even length.
* `TauCeti.CompletedSymmetricFunction.mk_sum_stableSchur_eq_hsymmSum_mul_plethysticExp`,
  `TauCeti.CompletedSymmetricFunction.mk_sum_stableSchur_eq_esymmSum_mul_plethysticExp`: the sum of
  all Schur functions is `Ω · Ω[e₂]` and `(Σₙ eₙ) · Ω[h₂]`.
* In `d` variables, `Ω[e₂]` and `Ω[h₂]` are the inverses of `∏_(i<j) (1 - xᵢ xⱼ)` and
  `∏_(i≤j) (1 - xᵢ xⱼ)`:
  `TauCeti.CompletedSymmetricFunction.specialization_plethysticExp_stableEsymm_two_mul_prod_one_sub`
  and
  `TauCeti.CompletedSymmetricFunction.specialization_plethysticExp_stableHsymm_two_mul_prod_one_sub`

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 5, Examples 4 and 5, and Section 8.
* N. A. Loehr and J. B. Remmel, *A computational and combinatorial exposé of plethystic
  calculus*, J. Algebraic Combin. 33 (2011), Section 2: the plethystic exponential.
-/

public section

open _root_.DirectSum YoungDiagram

namespace TauCeti

open PreLambdaStructure

namespace CompletedSymmetricFunction

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}

open scoped Classical in
/-- **Littlewood's identity for the diagrams with even columns, as a plethystic exponential**: if
`1` is a line element of the coefficients, `Ω[e₂] = Σ_μ s_μ` in the completion, the sum over the
partitions `μ` whose diagram has all its columns of even length. -/
theorem plethysticExp_stableEsymm_two (h1 : Λ.IsLine 1) :
    plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stableEsymm A 2)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero) =
      mk fun n => ∑ μ : n.Partition with ∀ j, Even ((ofPartition μ).colLen j), stableSchur A μ :=
  ext fun m => by
    rw [coeff_plethysticExp_toGradedCompletion_of_mem _ (of_mem_summand 2 _), coeff_mk, map_sum,
      SymmetricFunction.sum_forall_even_colLen_of_stableSchur_eq_ite h1]

open scoped Classical in
/-- **Littlewood's identity for the diagrams with even rows, as a plethystic exponential**: if `1`
is a line element of the coefficients, `Ω[h₂] = Σ_μ s_μ` in the completion, the sum over the
partitions `μ` whose diagram has all its rows of even length, that is, whose parts are all
even. -/
theorem plethysticExp_stableHsymm_two (h1 : Λ.IsLine 1) :
    plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stableHsymm A 2)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero) =
      mk fun n => ∑ μ : n.Partition with ∀ i, Even ((ofPartition μ).rowLen i), stableSchur A μ :=
  ext fun m => by
    rw [coeff_plethysticExp_toGradedCompletion_of_mem _ (of_mem_summand 2 _), coeff_mk, map_sum,
      SymmetricFunction.sum_forall_even_rowLen_of_stableSchur_eq_ite h1]

/-- **Littlewood's identity for the sum of all Schur functions**: if `1` is a line element of the
coefficients, `Σ_λ s_λ = Ω · Ω[e₂]` in the completion, the sum over all partitions `λ`. -/
theorem mk_sum_stableSchur_eq_hsymmSum_mul_plethysticExp (h1 : Λ.IsLine 1) :
    mk (fun n => ∑ μ : n.Partition, stableSchur A μ) =
      hsymmSum A * plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stableEsymm A 2)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero) := by
  rw [plethysticExp_stableEsymm_two h1]
  exact mk_sum_stableSchur_eq_hsymmSum_mul_mk_sum_forall_even_colLen

/-- **Littlewood's identity for the sum of all Schur functions, through the diagrams with even
rows**: if `1` is a line element of the coefficients, `Σ_λ s_λ = (Σₙ eₙ) · Ω[h₂]` in the
completion, the sum over all partitions `λ`. -/
theorem mk_sum_stableSchur_eq_esymmSum_mul_plethysticExp (h1 : Λ.IsLine 1) :
    mk (fun n => ∑ μ : n.Partition, stableSchur A μ) =
      esymmSum A * plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stableHsymm A 2)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero) := by
  rw [plethysticExp_stableHsymm_two h1]
  exact mk_sum_stableSchur_eq_esymmSum_mul_mk_sum_forall_even_rowLen

/-- **`Ω[e₂]` in `d` variables**: if `1` is a line element of the coefficients, the specialization
of `Ω[e₂]` to `d` variables is the inverse of `∏_(i<j) (1 - xᵢ xⱼ)`. -/
theorem specialization_plethysticExp_stableEsymm_two_mul_prod_one_sub (h1 : Λ.IsLine 1) (d : ℕ) :
    specialization A d (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stableEsymm A 2)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero)) *
      ∏ p : Fin d × Fin d with p.1 < p.2, (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2) = 1 := by
  rw [plethysticExp_stableEsymm_two h1]
  exact specialization_mk_sum_forall_even_colLen_mul_prod_one_sub d

/-- **`Ω[h₂]` in `d` variables**: if `1` is a line element of the coefficients, the specialization
of `Ω[h₂]` to `d` variables is the inverse of `∏_(i≤j) (1 - xᵢ xⱼ)`. -/
theorem specialization_plethysticExp_stableHsymm_two_mul_prod_one_sub (h1 : Λ.IsLine 1) (d : ℕ) :
    specialization A d (plethysticExp (symmetricFunction_lambda_mem_summand_of_ne_zero Λ)
        (toGradedCompletion _ (of _ 2 (stableHsymm A 2)))
        (coeff_toGradedCompletion_of_mem_ne (of_mem_summand 2 _) two_ne_zero)) *
      ∏ p : Fin d × Fin d with p.1 ≤ p.2, (1 - MvPowerSeries.X p.1 * MvPowerSeries.X p.2) = 1 := by
  rw [plethysticExp_stableHsymm_two h1]
  exact specialization_mk_sum_forall_even_rowLen_mul_prod_one_sub d

end CompletedSymmetricFunction

end TauCeti
