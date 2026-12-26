/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.WeightedGenFun
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Combinatorics.Enumerative.Partition.FiniteSupport
import TauCeti.RingTheory.Polynomial.Monic.Factorization

/-!
# Families of partitions indexed by monic irreducible polynomials

Over a field `F`, the similarity class of an `n × n` matrix is described by a function `Φ` from the
monic irreducible polynomials to partitions, nonempty at finitely many `f`, with
`∑ f, |Φ f| * deg f = n`: the parts of `Φ f` are the exponents `e` of the summands `F[X] ⧸ (f ^ e)`
of the associated `F[X]`-module. This file counts these functions `Φ` when `F` is a finite field
with `q` elements.

The function `Φ` is determined by the monic polynomials `g i = ∏ f, f ^ m_i (Φ f)`, where `m_i` is
the number of parts equal to `i`, and these are subject only to `∑ i, i * deg (g i) = n`. As there
are `q ^ k` monic polynomials of degree `k`, the number of functions is `∑ μ, q ^ ℓ(μ)`, over the
partitions `μ` of `n` with `ℓ(μ)` parts.

## Main results

* `TauCeti.Polynomial.finite_monicIrreducible_partitionFamily`: there are finitely many such `Φ`.
* `TauCeti.Polynomial.natCard_monicIrreducible_partitionFamily`: they number `∑ μ, q ^ ℓ(μ)`.
* `TauCeti.Polynomial.mk_natCard_monicIrreducible_partitionFamily`: their generating function is
  `Nat.Partition.partCountGenFun q`.
* `TauCeti.Polynomial.mk_natCard_monicIrreducible_partitionFamily_mul_tprod`: it is the inverse of
  `∏_{j ≥ 1} (1 - q X ^ j)`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Section 1.10, Proposition 1.10.2 and its proof.
* The count is `card_orbitTypes_eq_sum_partitions` in
  `EnumerativeCombinatorics/FiniteFieldMatrix/OrbitTypeCount.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics)
  (Colin Defant, Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, whose proof is
  followed here.
-/

public section

open Polynomial PowerSeries.WithPiTopology

namespace TauCeti.Polynomial

variable (F : Type*) [Field F] [Finite F]

private theorem finite_natDegree_eq (k : ℕ) :
    {f : MonicIrreducible F | f.val.natDegree = k}.Finite :=
  (finite_monicIrreducible_natDegree_le F k).subset fun _ hf ↦ hf.le

/-- Over a finite field there are finitely many functions `Φ` from the monic irreducible polynomials
to partitions, nonempty at finitely many `f`, with `∑ f, |Φ f| * deg f = n`. -/
theorem finite_monicIrreducible_partitionFamily (n : ℕ) :
    Finite {Φ : MonicIrreducible F → Σ m, Nat.Partition m //
      {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = n} :=
  finite_partitionFamily (fun f ↦ f.property.2.natDegree_pos.ne') (finite_natDegree_eq F) n

/-- **The number of orbit types.** Over a field with `q` elements, the functions `Φ` from the monic
irreducible polynomials to partitions, nonempty at finitely many `f`, with
`∑ f, |Φ f| * deg f = n`, number `∑ μ, q ^ ℓ(μ)`, where `μ` runs over the partitions of `n` and
`ℓ(μ)` is its number of parts. -/
theorem natCard_monicIrreducible_partitionFamily (n : ℕ) :
    Nat.card {Φ : MonicIrreducible F → Σ m, Nat.Partition m //
        {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = n} =
      ∑ μ : n.Partition, Nat.card F ^ μ.parts.card := by
  rw [natCard_partitionFamily (fun f ↦ f.property.2.natDegree_pos.ne') (finite_natDegree_eq F)]
  simp_rw [natCard_multiset_monicIrreducible, Finset.prod_pow_eq_pow_sum,
    Multiset.toFinset_sum_count_eq]

/-- The generating function, in the size `n`, of the numbers of functions `Φ` counted by
`TauCeti.Polynomial.natCard_monicIrreducible_partitionFamily` is the generating function of
partitions in which each part has weight `q`, the number of elements of the field. -/
theorem mk_natCard_monicIrreducible_partitionFamily (R : Type*) [Semiring R] :
    PowerSeries.mk (fun n ↦ (Nat.card {Φ : MonicIrreducible F → Σ m, Nat.Partition m //
        {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = n} : R)) =
      Nat.Partition.partCountGenFun (Nat.card F : R) := by
  ext n
  simp [natCard_monicIrreducible_partitionFamily]

/-- The generating function of the numbers of functions `Φ` counted by
`TauCeti.Polynomial.natCard_monicIrreducible_partitionFamily` is `∏_{j ≥ 1} (1 - q X ^ j)⁻¹`, stated
with the denominator cleared; the product is taken in the coefficientwise topology. -/
theorem mk_natCard_monicIrreducible_partitionFamily_mul_tprod (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.mk (fun n ↦ (Nat.card {Φ : MonicIrreducible F → Σ m, Nat.Partition m //
        {f | (Φ f).1 ≠ 0}.Finite ∧ ∑ᶠ f, (Φ f).1 * f.val.natDegree = n} : R)) *
      ∏' j : ℕ, (1 - PowerSeries.C (Nat.card F : R) * PowerSeries.X ^ (j + 1)) = 1 := by
  rw [mk_natCard_monicIrreducible_partitionFamily,
    Nat.Partition.partCountGenFun_mul_tprod_one_sub]

end TauCeti.Polynomial
