/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Centralizer
public import TauCeti.RepresentationTheory.Symmetric.Partitions
import TauCeti.Data.Nat.Cast.IsUnit

/-!
# Conjugacy class sizes in the symmetric group

The conjugacy classes of `Equiv.Perm α` are indexed by partitions of `Fintype.card α` through
`Equiv.Perm.partition`.  This file computes the size of each class.  The weight attached to a
partition `μ` is

`zPart μ = ∏ i, i ^ mᵢ * mᵢ !`,

where `mᵢ = partMultiplicity μ i` is the multiplicity of the part `i` in `μ`, that is, Mathlib's
`μ.parts.count i`.  It is the order of the centralizer of any permutation with partition `μ`, so
the class of such a permutation has `n ! / zPart μ` elements.

The main results are `nat_card_centralizer_eq_zPart`, the multiplicative class-size formula
`card_partition_mul_zPart` with its transported form `card_partition_parts_mul_zPart_fin`, and the
normalisation `sum_factorial_div_zPart`, which says the class sizes add up to `n !`.  In any
semiring in which `n !` is a unit, `IsUnit.sum_inverse_zPart` says the normalised class sizes
`1 / zPart μ` add up to one.  These are the weights in the orthogonality relations for the
characters of the symmetric group.  The last section reads the formula on a conjugacy class
itself rather than on a fibre of the partition map, as
`ConjClasses.card_carrier_mul_zPart`, and specializes it to the class attached to a partition,
`card_carrier_partitionEquivConjClasses` being the form those orthogonality relations consume.
With these class sizes `sum_partitionEquivConjClasses_symm_mk` groups a sum over `Sₙ` by cycle type.

Mathlib counts permutations of a given *cycle type*, a multiset recording only the cycles of length
at least two (`Equiv.Perm.nat_card_centralizer`, `Equiv.Perm.card_isConj_mul_eq`).  The translation
to partitions, which record the fixed points as parts equal to one, is `zPart_partition`.

Partitions of `Fintype.card α` and of `n` are different types even when `Fintype.card α = n`, so
the statements about `Equiv.Perm (Fin n)` describe the permutations with partition `μ` by the
equality `σ.partition.parts = μ.parts` of the underlying multisets, which determines the partition.

## References

* Mathlib's `Mathlib.GroupTheory.Perm.Centralizer`, for the cycle-type count.
-/

public section

namespace TauCeti

-- `_root_.Nat` is spelled out: importing the named partitions brings `TauCeti.Nat.Partition`,
-- hence the namespace `TauCeti.Nat`, into scope, which makes a bare `Nat` here ambiguous.
open Equiv _root_.Nat

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The multiplicity `mᵢ` of the part `i` in the partition `μ`: the number of parts of `μ` equal
to `i`.  This is the `mᵢ` of the weight `zPart μ = ∏ᵢ i ^ mᵢ · mᵢ !`.

It is Mathlib's `Multiset.count` on the parts; `partMultiplicity_eq_count` is a `simp` lemma, so
proofs about multiplicities are carried out with the `Multiset.count` API. -/
def partMultiplicity {n : ℕ} (μ : n.Partition) (i : ℕ) : ℕ :=
  μ.parts.count i

/-- The multiplicity of a part is its count in the multiset of parts. -/
@[simp]
theorem partMultiplicity_eq_count {n : ℕ} (μ : n.Partition) (i : ℕ) :
    partMultiplicity μ i = μ.parts.count i := by
  simp only [partMultiplicity]

/-- The weight `z_μ = ∏ᵢ i ^ mᵢ · mᵢ !` of a partition `μ`, where `mᵢ = partMultiplicity μ i` is
the multiplicity of the part `i`.

It is the order of the centralizer of a permutation whose cycle lengths are the parts of `μ`, so
the conjugacy class of that permutation has `n ! / zPart μ` elements. -/
def zPart {n : ℕ} (μ : n.Partition) : ℕ :=
  ∏ i ∈ μ.parts.toFinset, i ^ partMultiplicity μ i * (partMultiplicity μ i)!

/-- The weight depends only on the multiset of parts, so it is unchanged by transporting a
partition along an equality of the number being partitioned. -/
theorem zPart_congr {m n : ℕ} {μ : m.Partition} {ν : n.Partition} (h : μ.parts = ν.parts) :
    zPart μ = zPart ν := by
  simp only [zPart, partMultiplicity_eq_count, h]

/-- The defining product may be taken over any finite set of naturals containing the parts: the
extra factors are `i ^ 0 * 0 ! = 1`. -/
theorem zPart_eq_prod_of_subset {n : ℕ} (μ : n.Partition) {s : Finset ℕ}
    (hs : μ.parts.toFinset ⊆ s) :
    zPart μ = ∏ i ∈ s, i ^ μ.parts.count i * (μ.parts.count i)! := by
  simp only [zPart, partMultiplicity_eq_count]
  refine Finset.prod_subset hs fun i _ hi => ?_
  rw [Multiset.count_eq_zero_of_notMem (by simpa using hi)]
  simp

/-- The defining equation of `zPart`: the product of `i ^ mᵢ * mᵢ !` over the parts `i` of `μ`,
with `mᵢ = partMultiplicity μ i`, the case `s = μ.parts.toFinset` of `zPart_eq_prod_of_subset`. -/
theorem zPart_def {n : ℕ} (μ : n.Partition) :
    zPart μ = ∏ i ∈ μ.parts.toFinset, i ^ partMultiplicity μ i * (partMultiplicity μ i)! := by
  simp only [partMultiplicity_eq_count]
  exact zPart_eq_prod_of_subset μ Finset.Subset.rfl

/-- The weight of a partition is positive; the parts of a partition are positive. -/
theorem zPart_pos {n : ℕ} (μ : n.Partition) : 0 < zPart μ := by
  refine Finset.prod_pos fun i hi => ?_
  have hi' : 0 < i := μ.parts_pos (Multiset.mem_toFinset.mp hi)
  positivity

/-- The weight of the one-part partition of `n` is `n`: for `2 ≤ n` an `n`-cycle commutes exactly
with its own powers, and for `n = 1` the centralizer is the trivial group. -/
@[simp]
theorem zPart_indiscrete {n : ℕ} (hn : n ≠ 0) : zPart (Nat.Partition.indiscrete n) = n := by
  simp [zPart, Nat.Partition.indiscrete_parts hn]

/-- The weight of the partition of a permutation, in terms of its cycle type.

Mathlib's cycle type omits the fixed points; they contribute the single extra factor `1 ^ k * k !`,
where `k` is the number of fixed points. -/
theorem zPart_partition (σ : Equiv.Perm α) :
    zPart σ.partition =
      (Fintype.card α - σ.cycleType.sum)! * σ.cycleType.prod *
        ∏ i ∈ σ.cycleType.toFinset, (σ.cycleType.count i)! := by
  set m := σ.cycleType with _
  set k := Fintype.card α - σ.supportFinset.card with hk
  have hparts : σ.partition.parts = m + Multiset.replicate k 1 := Equiv.Perm.parts_partition
  have h1 : (1 : ℕ) ∉ m := fun h => by simpa using Equiv.Perm.two_le_of_mem_cycleType h
  have hsub : σ.partition.parts.toFinset ⊆ insert 1 m.toFinset := by
    intro i hi
    rw [Multiset.mem_toFinset, hparts, Multiset.mem_add] at hi
    rcases hi with h | h
    · exact Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr h)
    · exact Finset.mem_insert.mpr (Or.inl (Multiset.eq_of_mem_replicate h))
  have hcount : ∀ i ∈ m.toFinset, σ.partition.parts.count i = m.count i := by
    intro i hi
    have hne : (1 : ℕ) ≠ i := fun h => h1 (h ▸ Multiset.mem_toFinset.mp hi)
    rw [hparts, Multiset.count_add, Multiset.count_replicate, ite_eq_right hne, add_zero]
  have hcount_one : σ.partition.parts.count 1 = k := by
    rw [hparts, Multiset.count_add, Multiset.count_eq_zero_of_notMem h1,
      Multiset.count_replicate_self, zero_add]
  rw [zPart_eq_prod_of_subset σ.partition hsub,
    Finset.prod_insert (by simpa using h1), hcount_one,
    Finset.prod_congr rfl (fun i hi => by rw [hcount i hi]), Finset.prod_mul_distrib,
    ← Finset.prod_multiset_count, one_pow, one_mul, hk, Equiv.Perm.sum_cycleType]
  ring

/-- **The weight of the partition of the identity is the order of the group**: the cycle type of
the identity is empty, so all `Fintype.card α` of its parts equal `1`. -/
theorem zPart_partition_one (α : Type*) [Fintype α] [DecidableEq α] :
    zPart ((1 : Equiv.Perm α).partition) = (Fintype.card α)! := by
  simpa using zPart_partition (1 : Equiv.Perm α)

/-- The centralizer of a permutation has order the weight of its partition. -/
theorem nat_card_centralizer_eq_zPart (σ : Equiv.Perm α) :
    Nat.card (Subgroup.centralizer {σ}) = zPart σ.partition := by
  rw [zPart_partition, Equiv.Perm.nat_card_centralizer]

/-- The class-size formula in its conjugacy formulation: the conjugacy class of `σ` has
`(Fintype.card α)! / zPart σ.partition` elements. -/
theorem card_isConj_mul_zPart (σ : Equiv.Perm α) :
    Nat.card {τ : Equiv.Perm α | IsConj σ τ} * zPart σ.partition = (Fintype.card α)! := by
  rw [zPart_partition]
  exact Equiv.Perm.card_isConj_mul_eq σ

/-- The class-size formula: the permutations with partition `μ` number
`(Fintype.card α)! / zPart μ`.

Stated multiplicatively, so it carries no divisibility obligation; the quotient form is
`card_partition_div_zPart`. -/
theorem card_partition_mul_zPart (μ : (Fintype.card α).Partition) :
    Nat.card {σ : Equiv.Perm α // σ.partition = μ} * zPart μ = (Fintype.card α)! := by
  obtain ⟨g, hg⟩ := exists_perm_partition_eq μ
  have hcongr : Nat.card {σ : Equiv.Perm α // σ.partition = μ} =
      Nat.card {τ : Equiv.Perm α | IsConj g τ} :=
    Nat.card_congr <| Equiv.subtypeEquivRight fun τ => by
      rw [Set.mem_ofPred_eq, Equiv.Perm.partition_eq_of_isConj, hg, eq_comm]
  rw [hcongr, ← hg]
  exact card_isConj_mul_zPart g

/-- The class-size formula transported along an equality `Fintype.card α = n`. -/
theorem card_partition_parts_mul_zPart {n : ℕ} (h : Fintype.card α = n) (μ : n.Partition) :
    Nat.card {σ : Equiv.Perm α // σ.partition.parts = μ.parts} * zPart μ = n ! := by
  subst h
  have hfib : {σ : Equiv.Perm α // σ.partition.parts = μ.parts} =
      {σ : Equiv.Perm α // σ.partition = μ} := by
    congr 1 with σ
    exact ⟨Nat.Partition.ext, fun hσ => by rw [hσ]⟩
  rw [hfib]
  exact card_partition_mul_zPart μ

/-- The class-size formula for `Equiv.Perm (Fin n)`: the permutations with partition `μ` number
`n ! / zPart μ`. -/
theorem card_partition_parts_mul_zPart_fin (n : ℕ) (μ : n.Partition) :
    Nat.card {σ : Equiv.Perm (Fin n) // σ.partition.parts = μ.parts} * zPart μ = n ! :=
  card_partition_parts_mul_zPart (Fintype.card_fin n) μ

/-- The weight of a partition of `n` divides `n !`. -/
theorem zPart_dvd_factorial {n : ℕ} (μ : n.Partition) : zPart μ ∣ n ! :=
  ⟨_, ((card_partition_parts_mul_zPart_fin n μ).symm.trans (mul_comm _ _))⟩

/-- The quotient form of the class-size formula: the permutations with partition `μ` number
`(Fintype.card α)! / zPart μ`. -/
theorem card_partition_div_zPart (μ : (Fintype.card α).Partition) :
    Nat.card {σ : Equiv.Perm α // σ.partition = μ} = (Fintype.card α)! / zPart μ :=
  (Nat.div_eq_of_eq_mul_left (zPart_pos μ) (card_partition_mul_zPart μ).symm).symm

/-- The quotient form of the class-size formula, transported along an equality
`Fintype.card α = n`. -/
theorem card_partition_parts_div_zPart {n : ℕ} (h : Fintype.card α = n) (μ : n.Partition) :
    Nat.card {σ : Equiv.Perm α // σ.partition.parts = μ.parts} = n ! / zPart μ :=
  (Nat.div_eq_of_eq_mul_left (zPart_pos μ) (card_partition_parts_mul_zPart h μ).symm).symm

/-- The quotient form of the class-size formula for `Equiv.Perm (Fin n)`. -/
theorem card_partition_parts_div_zPart_fin (n : ℕ) (μ : n.Partition) :
    Nat.card {σ : Equiv.Perm (Fin n) // σ.partition.parts = μ.parts} = n ! / zPart μ :=
  card_partition_parts_div_zPart (Fintype.card_fin n) μ

/-- The permutations of `α` whose partition is the one-part partition of `n = Fintype.card α`
number `(n - 1)!`.

For `2 ≤ n` these are the `n`-cycles.  For `n ≤ 1` the fibre is the identity alone and both sides
are `1`, but the identity is not a cycle in Mathlib's sense: the one-part partition of `0` has no
parts, and that of `1` has the single part `1`, which is the partition of the identity of a
one-element type. -/
theorem card_partition_indiscrete :
    Nat.card {σ : Equiv.Perm α // σ.partition = Nat.Partition.indiscrete (Fintype.card α)} =
      (Fintype.card α - 1)! := by
  rw [card_partition_div_zPart]
  rcases eq_or_ne (Fintype.card α) 0 with h | hn
  · rw [h]
    simp [zPart_def]
  · rw [zPart_indiscrete hn]
    exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hn)
      (by rw [mul_comm, Nat.mul_factorial_pred hn])

/-- The count of the permutations with the one-part partition, transported along an equality
`Fintype.card α = n`. -/
theorem card_partition_parts_indiscrete {n : ℕ} (h : Fintype.card α = n) :
    Nat.card {σ : Equiv.Perm α //
      σ.partition.parts = (Nat.Partition.indiscrete n).parts} = (n - 1)! := by
  subst h
  exact Eq.trans (Nat.card_congr <| Equiv.subtypeEquivRight fun σ =>
    ⟨Nat.Partition.ext, fun hσ => by rw [hσ]⟩) card_partition_indiscrete

/-- There are `(n - 1)!` `n`-cycles in `Equiv.Perm (Fin n)` when `2 ≤ n`; for `n ≤ 1` the fibre is
the identity permutation of `Fin n`, which is not a cycle, and both sides are `1`. -/
theorem card_partition_parts_indiscrete_fin (n : ℕ) :
    Nat.card {σ : Equiv.Perm (Fin n) //
      σ.partition.parts = (Nat.Partition.indiscrete n).parts} = (n - 1)! :=
  card_partition_parts_indiscrete (Fintype.card_fin n)

/-- The permutations of a finite type are partitioned by their partitions. -/
theorem sum_card_partition (α : Type*) [Fintype α] [DecidableEq α] :
    ∑ μ : (Fintype.card α).Partition, Nat.card {σ : Equiv.Perm α // σ.partition = μ} =
      (Fintype.card α)! := by
  classical
  have h : Nat.card (Σ μ : (Fintype.card α).Partition, {σ : Equiv.Perm α // σ.partition = μ}) =
      Nat.card (Equiv.Perm α) :=
    Nat.card_congr (Equiv.sigmaFiberEquiv _)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Fintype.card_perm] at h
  simpa [Nat.card_eq_fintype_card] using h

/-- The fibre decomposition transported along an equality `Fintype.card α = n`. -/
theorem sum_card_partition_parts {n : ℕ} (α : Type*) [Fintype α] [DecidableEq α]
    (h : Fintype.card α = n) :
    ∑ μ : n.Partition, Nat.card {σ : Equiv.Perm α // σ.partition.parts = μ.parts} = n ! := by
  subst h
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) (sum_card_partition α)
  exact Nat.card_congr <| Equiv.subtypeEquivRight fun σ =>
    ⟨Nat.Partition.ext, fun hσ => by rw [hσ]⟩

/-- The class sizes add up to the order of the group.  Every division here is exact, by
`zPart_dvd_factorial`.

This is the natural-number form of the normalisation of the orthogonality weights; the identity
`∑_μ 1 / z_μ = 1`, which divides this one by `n !`, is `IsUnit.sum_inverse_zPart`. -/
theorem sum_factorial_div_zPart (n : ℕ) : ∑ μ : n.Partition, n ! / zPart μ = n ! :=
  Eq.trans (Finset.sum_congr rfl fun μ _ => (card_partition_parts_div_zPart_fin n μ).symm)
    (sum_card_partition_parts (Fin n) (Fintype.card_fin n))

/-- **The orthogonality weights add up to one**: `∑_μ 1 / z_μ = 1`, summed over the partitions `μ`
of `n`, in any semiring in which `n !` is a unit.  Each `zPart μ` divides `n !`, so its cast is
also a unit, even without commutativity.  Multiplying through by `n !` gives the class-size sum
`TauCeti.sum_factorial_div_zPart`. -/
theorem _root_.IsUnit.sum_inverse_zPart {R : Type*} [Semiring R] {n : ℕ}
    (hn : IsUnit (n ! : R)) :
    ∑ μ : n.Partition, Ring.inverse (zPart μ : R) = 1 := by
  apply hn.mul_left_cancel
  rw [Finset.mul_sum, mul_one]
  calc
    _ = ∑ μ : n.Partition, ((n ! / zPart μ : ℕ) : R) := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      have hd := zPart_dvd_factorial μ
      rw [eq_comm, Ring.eq_mul_inverse_iff_mul_eq _ _ _ (hn.natCast_of_dvd hd),
        ← Nat.cast_mul, Nat.div_mul_cancel hd]
    _ = _ := by rw [← Nat.cast_sum, sum_factorial_div_zPart]

/-! ### The class attached to a partition -/

/-- The weight of the partition indexing the class of `σ` is the weight of the partition of `σ`:
the transport `TauCeti.parts_partitionEquivConjClasses_symm_mk` leaves the parts, hence the
weight, alone.

For a general finite type the equivalence carries no transport, and
`TauCeti.partitionEquivPermConjClasses_symm_mk` already identifies the indexing partition with
`σ.partition` itself, so no separate statement is needed there. -/
theorem zPart_partitionEquivConjClasses_symm_mk (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    zPart ((partitionEquivConjClasses n).symm (ConjClasses.mk σ)) = zPart σ.partition :=
  zPart_congr (parts_partitionEquivConjClasses_symm_mk n σ)

/-- **The multiplicative class-size formula on a conjugacy class**: the cardinality of a
conjugacy class `C` of permutations of `α`, multiplied by
`zPart (permConjClassPartition C)`, is `(Fintype.card α)!`. This is
`TauCeti.card_isConj_mul_zPart` read on the class itself rather than on the permutations conjugate
to a representative. -/
theorem _root_.ConjClasses.card_carrier_mul_zPart (C : ConjClasses (Equiv.Perm α)) :
    Nat.card C.carrier * zPart (permConjClassPartition C) = (Fintype.card α)! := by
  obtain ⟨σ, rfl⟩ := ConjClasses.exists_rep C
  have hcarrier : (ConjClasses.mk σ).carrier = {τ : Equiv.Perm α | IsConj σ τ} := by
    ext τ
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, Set.mem_ofPred_eq,
      isConj_comm]
  rw [hcarrier, permConjClassPartition_mk]
  simpa using card_isConj_mul_zPart σ

/-- The multiplicative class-size formula on the class attached to a partition: the cardinality
of `TauCeti.partitionEquivPermConjClasses α p`, multiplied by `zPart p`, is
`(Fintype.card α)!`. -/
theorem card_carrier_partitionEquivPermConjClasses_mul_zPart (p : (Fintype.card α).Partition) :
    Nat.card (partitionEquivPermConjClasses α p).carrier * zPart p = (Fintype.card α)! := by
  simpa using (partitionEquivPermConjClasses α p).card_carrier_mul_zPart

/-- The quotient form of `TauCeti.card_carrier_partitionEquivPermConjClasses_mul_zPart`. -/
theorem card_carrier_partitionEquivPermConjClasses (p : (Fintype.card α).Partition) :
    Nat.card (partitionEquivPermConjClasses α p).carrier = (Fintype.card α)! / zPart p :=
  (Nat.div_eq_of_eq_mul_left (zPart_pos p)
    (card_carrier_partitionEquivPermConjClasses_mul_zPart p).symm).symm

/-- The multiplicative class-size formula on the class attached to a partition, for
`Equiv.Perm (Fin n)`: the cardinality of `TauCeti.partitionEquivConjClasses n ν`, multiplied by
`zPart ν`, is `n !`. This is `ConjClasses.card_carrier_mul_zPart` with the transport along
`Fintype.card (Fin n) = n` carried out; it is the form the orthogonality relations consume. -/
theorem card_carrier_partitionEquivConjClasses_mul_zPart {n : ℕ} (ν : n.Partition) :
    Nat.card (partitionEquivConjClasses n ν).carrier * zPart ν = n ! := by
  have h := (partitionEquivConjClasses n ν).card_carrier_mul_zPart
  rwa [permConjClassPartition_partitionEquivConjClasses,
    zPart_congr (parts_equivCast (Fintype.card_fin n).symm ν), Fintype.card_fin] at h

/-- The quotient form of `TauCeti.card_carrier_partitionEquivConjClasses_mul_zPart`. -/
theorem card_carrier_partitionEquivConjClasses {n : ℕ} (ν : n.Partition) :
    Nat.card (partitionEquivConjClasses n ν).carrier = n ! / zPart ν :=
  (Nat.div_eq_of_eq_mul_left (zPart_pos ν)
    (card_carrier_partitionEquivConjClasses_mul_zPart ν).symm).symm

/-- **A sum over `Sₙ` grouped by cycle type**: a function of the partition indexing the class of a
permutation is summed over the partitions `ν` of `n` with the class sizes `n ! / zPart ν` as
multiplicities. -/
theorem sum_partitionEquivConjClasses_symm_mk {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : n.Partition → M) :
    ∑ σ : Equiv.Perm (Fin n), f ((partitionEquivConjClasses n).symm (ConjClasses.mk σ)) =
      ∑ ν : n.Partition, (n ! / zPart ν) • f ν := by
  classical
  rw [Finset.sum_comp (fun C ↦ f ((partitionEquivConjClasses n).symm C)) ConjClasses.mk,
    Finset.image_univ_of_surjective ConjClasses.mk_surjective,
    ← (partitionEquivConjClasses n).sum_comp]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Equiv.symm_apply_apply, ← card_carrier_partitionEquivConjClasses,
    ConjClasses.carrier_eq_preimage_mk, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

end TauCeti
