/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.Permutations

/-!
# The exponential formula for sums over partitions

For a sequence `a` in a commutative `ℚ`-algebra,

`exp (∑_{n ≥ 1} aₙ Xⁿ / n) = ∑ₙ (∑_{μ ⊢ n} z_μ⁻¹ ∏ᵢ a_{μᵢ}) Xⁿ`,

where `z_μ` is the order of the centralizer of a permutation of cycle type `μ`
(`TauCeti.zPart`). The coefficient of `Xⁿ` is the average of `∏ a_{length c}`, over the cycles `c`
of a permutation, over all permutations of `n` letters. This turns identities between generating
series that are products of exponentials into identities between sums over partitions, such as the
Cauchy kernels of the scalar products on symmetric functions that are diagonal in the power sums.

It is the exponential formula for permutations, `TauCeti.egf_sum_prod_cycleWeight`, with the
permutations grouped by cycle type: `n! / z_μ` of the permutations of `n` letters have the parts of
`μ` as their cycle lengths. For the power sums `aₙ = pₙ` it is the formula
`∑ₙ hₙ Xⁿ = exp (∑ pₙ Xⁿ / n)` with `hₙ = ∑_{μ ⊢ n} z_μ⁻¹ p_μ`.

## Main results

* `TauCeti.subst_exp_mk_inv_smul_eq_mk_sum_partition`: the exponential formula.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2, (2.10) and (2.14).
-/

public section

namespace TauCeti

open Equiv Finset PowerSeries

open scoped _root_.Nat

/-- **The exponential formula for sums over partitions**: for a sequence `a` in a commutative
`ℚ`-algebra, `exp (∑ₙ aₙ Xⁿ / n) = ∑ₙ (∑_{μ ⊢ n} z_μ⁻¹ ∏ᵢ a_{μᵢ}) Xⁿ`. The value `a 0` is not used,
since `(0 : ℚ)⁻¹ = 0`. This is `TauCeti.egf_sum_prod_cycleWeight`, a sum over permutations, with
the permutations grouped by cycle type. -/
theorem subst_exp_mk_inv_smul_eq_mk_sum_partition {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : ℕ → A) :
    (exp A).subst (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • a n) =
      PowerSeries.mk fun n ↦ ∑ μ : n.Partition, (zPart μ : ℚ)⁻¹ • (μ.parts.map a).prod := by
  classical
  rw [← cycleSeries_def, ← egf_sum_prod_cycleWeight]
  ext n
  -- the partition of `n` into the cycle lengths of a permutation of `Fin n`
  let c (σ : Perm (Fin n)) : n.Partition :=
    ⟨σ.partition.parts, σ.partition.parts_pos, by simpa using σ.partition.parts_sum⟩
  rw [coeff_egf, coeff_mk, ← sum_fiberwise univ c, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  have hterm (σ : Perm (Fin n)) (hσ : σ ∈ ({σ | c σ = μ} : Finset (Perm (Fin n)))) :
      (σ.partition.parts.map a).prod = (μ.parts.map a).prod := by
    rw [← (mem_filter.1 hσ).2]
  have hcard : #{σ | c σ = μ} * zPart μ = n ! := by
    rw [← card_partition_parts_mul_zPart_fin n μ, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    simp only [c, Nat.Partition.ext_iff]
  have hz : (zPart μ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (zPart_pos μ).ne'
  have hq : (1 / n ! : ℚ) * #{σ | c σ = μ} = (zPart μ : ℚ)⁻¹ := by
    rw [← hcard, Nat.cast_mul]
    have : (#{σ | c σ = μ} : ℚ) ≠ 0 := fun h => n.factorial_ne_zero <| by
      rw [← hcard, Nat.cast_eq_zero.1 h, zero_mul]
    field_simp
  rw [sum_congr rfl hterm, sum_const, ← Nat.cast_smul_eq_nsmul ℚ, ← Algebra.smul_def, smul_smul, hq]

end TauCeti
