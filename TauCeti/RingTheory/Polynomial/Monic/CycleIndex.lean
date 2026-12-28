/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import TauCeti.Combinatorics.Enumerative.Partition.FamilyGenFun

/-!
# Products over the monic irreducible polynomials of series indexed by partitions

Over a finite field `F`, the similarity class of an `n × n` matrix is described by a function `Φ`
from the monic irreducible polynomials to partitions, nonempty at finitely many `f`, with
`∑ f, |Φ f| * deg f = n`. The number of invertible matrices commuting with a matrix of the class is
a product `∏ f, z f (Φ f)`, and the cycle index of the `n × n` matrices, for weights `t f μ`, is the
sum over these `Φ` of `∏ f, t f (Φ f) / z f (Φ f)`.

This file proves that the generating function in `n` of such sums, for arbitrary `t` and `z` that
are `1` at the empty partition, is the product over `f` of the series
`∑ μ, t f μ / z f μ * X ^ (|μ| * deg f)`. No matrices are involved: to obtain Kung's cycle index
theorem from it, one takes for `z f μ` the number of automorphisms of the `F[X]`-module
`⨁ i, F[X] ⧸ (f ^ μ i)`.

## Main results

* `TauCeti.Polynomial.hasProd_monicIrreducible_mk_sum_partition`: the expansion of the product, for
  coefficients in a commutative semiring.
* `TauCeti.Polynomial.hasProd_monicIrreducible_mk_sum_partition_inv_smul`: its form with weights
  and denominators.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Section 1.10, Theorem 1.10.4.
* J. P. S. Kung, *The cycle structure of a linear transformation over a finite field*, Linear
  Algebra Appl. 36 (1981), 141–155.
* The statements are the part of `hasProd_matrixCycleIndicator` that does not mention matrices, in
  `EnumerativeCombinatorics/FiniteFieldMatrix/CycleIndicator.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Colin Defant, Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

open PowerSeries.WithPiTopology

namespace TauCeti.Polynomial

variable {F : Type*} [Field F] [Finite F]

/-- **Expansion of a product over the monic irreducible polynomials.** Let `F` be a finite field and
let the coefficients `c f μ` be `1` at the empty partition. The product over the monic irreducible
polynomials `f` of the series `∑ μ, c f μ * X ^ (|μ| * deg f)` converges in the coefficientwise
topology, for every topology on the coefficients, and the coefficient of `X ^ n` in the product is
the sum of `∏ f, c f (Φ f)` over the functions `Φ` from the monic irreducible polynomials to
partitions, nonempty at finitely many `f`, with `∑ f, |Φ f| * deg f = n`. -/
theorem hasProd_monicIrreducible_mk_sum_partition {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {c : MonicIrreducible F → (Σ k, Nat.Partition k) → R} (hc : ∀ f μ, μ.1 = 0 → c f μ = 1) :
    HasProd
      (fun f : MonicIrreducible F ↦ PowerSeries.mk fun m ↦
        if f.val.natDegree ∣ m then ∑ μ : (m / f.val.natDegree).Partition, c f ⟨_, μ⟩ else 0)
      (PowerSeries.mk fun n ↦
        ∑ᶠ Φ ∈ {Φ : MonicIrreducible F → Σ k, Nat.Partition k |
            {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = n},
          ∏ᶠ f, c f (Φ f)) :=
  Partition.hasProd_mk_sum_partition (fun f ↦ f.property.2.natDegree_pos.ne')
    (finite_monicIrreducible_natDegree_le F) hc

/-- A product of values `g f (Φ f)` that are `1` at the empty partition is the finite product over
the `f` at which `Φ` is nonempty. -/
private theorem finprod_apply_eq_prod {ι M : Type*} [CommMonoid M] {Φ : ι → Σ k, Nat.Partition k}
    (hΦ : {f | (Φ f).1 ≠ 0}.Finite) {g : ι → (Σ k, Nat.Partition k) → M}
    (hg : ∀ f μ, μ.1 = 0 → g f μ = 1) : ∏ᶠ f, g f (Φ f) = ∏ f ∈ hΦ.toFinset, g f (Φ f) :=
  finprod_eq_prod_of_mulSupport_subset_of_finite (s := {f | (Φ f).1 ≠ 0}) _
    (fun f hf h0 ↦ hf (hg f (Φ f) h0)) hΦ

/-- **The formal part of the cycle index theorem.** Let `F` be a finite field, let the weights
`t f μ` in a commutative algebra over a semifield `K` and the denominators `z f μ` in `K` be `1` at
the empty partition. The product over the monic irreducible polynomials `f` of the series
`∑ μ, (z f μ)⁻¹ • t f μ * X ^ (|μ| * deg f)` converges in the coefficientwise topology, for every
topology on the algebra, and the coefficient of `X ^ n` in the product is the sum of
`(∏ f, z f (Φ f))⁻¹ • ∏ f, t f (Φ f)` over the functions `Φ` from the monic irreducible polynomials
to partitions, nonempty at finitely many `f`, with `∑ f, |Φ f| * deg f = n`. -/
theorem hasProd_monicIrreducible_mk_sum_partition_inv_smul {K A : Type*} [Semifield K]
    [CommSemiring A] [Algebra K A] [TopologicalSpace A]
    {z : MonicIrreducible F → (Σ k, Nat.Partition k) → K}
    {t : MonicIrreducible F → (Σ k, Nat.Partition k) → A} (hz : ∀ f μ, μ.1 = 0 → z f μ = 1)
    (ht : ∀ f μ, μ.1 = 0 → t f μ = 1) :
    HasProd
      (fun f : MonicIrreducible F ↦ PowerSeries.mk fun m ↦
        if f.val.natDegree ∣ m then
          ∑ μ : (m / f.val.natDegree).Partition, (z f ⟨_, μ⟩)⁻¹ • t f ⟨_, μ⟩
        else 0)
      (PowerSeries.mk fun n ↦
        ∑ᶠ Φ ∈ {Φ : MonicIrreducible F → Σ k, Nat.Partition k |
            {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = n},
          (∏ᶠ f, z f (Φ f))⁻¹ • ∏ᶠ f, t f (Φ f)) := by
  convert hasProd_monicIrreducible_mk_sum_partition (F := F)
    (c := fun f μ ↦ (z f μ)⁻¹ • t f μ) fun f μ hμ ↦ by simp [hz f μ hμ, ht f μ hμ] using 3 with n
  refine finsum_mem_congr rfl fun Φ hΦ ↦ ?_
  rw [finprod_apply_eq_prod hΦ.1 hz, finprod_apply_eq_prod hΦ.1 ht,
    finprod_apply_eq_prod hΦ.1 (g := fun f μ ↦ (z f μ)⁻¹ • t f μ) fun f μ hμ ↦ by
      simp [hz f μ hμ, ht f μ hμ], Finset.prod_smul, Finset.prod_inv_distrib]

end TauCeti.Polynomial
