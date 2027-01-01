/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Union
public import TauCeti.RepresentationTheory.HeckeAlgebra.GelfandPair
import Mathlib.GroupTheory.Perm.Centralizer
import TauCeti.GroupTheory.DoubleCoset.Orbits

/-!
# The Gelfand pair of a perfect matching

Let `D` be a perfect matching of a set `α` with `2 n` points, that is, a fixed-point-free involution
of `α`, and let `K` be its centralizer in the group of permutations of `α`. For
`α = {1, …, 2 n}` this is the hyperoctahedral subgroup `H_n` of the symmetric group `S_{2 n}`, of
order `2 ^ n * n !`. The left cosets of `K` are the perfect matchings of `α`, the coset of `g`
corresponding to the matching `g D` obtained by relabelling `D` along `g`.

The *coset type* of a permutation `g` is the partition of `n` formed by the half-lengths of the
cycles in the union of the matchings `D` and `g D`. It is a complete invariant of the double coset
`K g K`, and every partition of `n` is a coset type, so the double cosets are indexed by the
partitions of `n`. Inversion exchanges the roles of the two matchings and preserves the coset type;
hence every double coset is closed under inversion, and by Gelfand's trick `(S_{2 n}, H_n)` is a
Gelfand pair over every commutative semiring.

If the coset type `μ` of `g` has `ℓ` parts, then `K g K` is the union of
`2 ^ n * n ! / (2 ^ ℓ * z_μ)` left cosets of `K`, and has
`(2 ^ n * n !) ^ 2 / (2 ^ ℓ * z_μ)` elements.

## Main definitions

* `TauCeti.PerfectMatching.quotientCentralizerEquiv`: the left cosets of the centralizer of `D` are
  the perfect matchings.
* `TauCeti.PerfectMatching.cosetType`: the coset type of a permutation relative to `D`.
* `TauCeti.PerfectMatching.doubleCosetEquivPartition`: the double cosets of the centralizer of `D`
  are the partitions of `n`.

## Main results

* `TauCeti.PerfectMatching.card_centralizer`: the centralizer of `D` has order `2 ^ n * n !`.
* `TauCeti.PerfectMatching.parts_cosetType_sumCongr`: relative to a disjoint sum of matchings, the
  coset type of a block permutation is the union of the coset types of its blocks.
* `TauCeti.PerfectMatching.isGelfandPair_centralizer`: the centralizer of a perfect matching is
  a Gelfand subgroup of the group of permutations.
* `TauCeti.PerfectMatching.card_doubleCosetQuotient_centralizer`: there are as many double cosets as
  partitions of `n`.
* `TauCeti.PerfectMatching.card_orbit_centralizer_mul_two_pow_mul_zPart`,
  `TauCeti.PerfectMatching.card_doubleCoset_centralizer_mul_two_pow_mul_zPart`: the number of left
  cosets in a double coset, and the number of its elements.
* `TauCeti.PerfectMatching.biInvariant_iff_factorsThrough_cosetType`: the bi-invariant functions are
  the functions of the coset type.
* `TauCeti.PerfectMatching.card_subtype_cosetType_eq_mul_two_pow_mul_zPart`: the number of
  permutations with a given coset type.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VII.2, (2.1)–(2.3), pp. 401–402.
-/

public section

open Equiv Equiv.Perm Subgroup
open scoped Nat

namespace TauCeti.PerfectMatching

variable {α : Type*}

/-! ### Cosets of the centralizer -/

/-- A permutation commutes with a perfect matching exactly when it preserves the matching. -/
theorem mem_centralizer_iff_congr_eq {D : PerfectMatching α} {g : Perm α} :
    g ∈ centralizer {D.val} ↔ congr g D = D := by
  have h : congr g D = D ↔ g * D.val * g⁻¹ = D.val := by
    rw [← permCongr_eq_mul, ← congr_val]
    exact Subtype.ext_iff
  rw [mem_centralizer_singleton_iff, h, mul_inv_eq_iff_eq_mul, commute_iff_eq]

/-- Two permutations carry `D` to the same perfect matching exactly when they lie in the same left
coset of the centralizer of `D`. -/
theorem congr_eq_congr_iff {D : PerfectMatching α} {g h : Perm α} :
    congr g D = congr h D ↔ g⁻¹ * h ∈ centralizer {D.val} := by
  rw [mem_centralizer_iff_congr_eq, congr_mul, Perm.inv_def, ← congr_symm, Equiv.symm_apply_eq,
    eq_comm]

/-- **The left cosets of the centralizer of a perfect matching `D` are the perfect matchings**: the
coset of `g` corresponds to the matching obtained by relabelling `D` along `g`. -/
noncomputable def quotientCentralizerEquiv [Finite α] (D : PerfectMatching α) :
    Perm α ⧸ centralizer {D.val} ≃ PerfectMatching α :=
  Equiv.ofBijective
    (Quotient.lift (fun g ↦ congr g D) fun _ _ h ↦
      congr_eq_congr_iff.2 (QuotientGroup.leftRel_apply.1 h))
    ⟨by rintro ⟨g⟩ ⟨h⟩ hgh; exact QuotientGroup.eq.2 (congr_eq_congr_iff.1 hgh),
      fun E ↦ (exists_congr_eq D E).elim fun g hg ↦ ⟨g, hg⟩⟩

@[simp]
theorem quotientCentralizerEquiv_mk [Finite α] (D : PerfectMatching α) (g : Perm α) :
    D.quotientCentralizerEquiv g = congr g D := (rfl)

/-- Translating a coset by `g` relabels the corresponding perfect matching along `g`. -/
@[simp]
theorem quotientCentralizerEquiv_smul [Finite α] (D : PerfectMatching α) (g : Perm α)
    (q : Perm α ⧸ centralizer {D.val}) :
    D.quotientCentralizerEquiv (g • q) = congr g (D.quotientCentralizerEquiv q) := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, quotientCentralizerEquiv_mk,
    quotientCentralizerEquiv_mk, congr_mul]

variable [Fintype α] {n : ℕ}

/-- The centralizer of a perfect matching of `2 n` points has order `2 ^ n * n !`. -/
theorem card_centralizer (D : PerfectMatching α) (hα : Fintype.card α = 2 * n) :
    Nat.card (centralizer {D.val}) = 2 ^ n * n ! := by
  classical
  rw [nat_card_centralizer, D.prop.cycleType_eq, hα, Nat.mul_div_cancel_left n two_pos]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [Multiset.toFinset_replicate, hn, mul_comm n]

/-! ### The coset type -/

/-- **The coset type** of a permutation `g` of `2 n` points relative to a perfect matching `D`: the
partition of `n` formed by the half-lengths of the cycles in the union of `D` and of the matching
obtained by relabelling `D` along `g`. -/
noncomputable def cosetType (D : PerfectMatching α) (hα : Fintype.card α = 2 * n) (g : Perm α) :
    n.Partition :=
  unionPartition D (congr g D) hα

variable (D : PerfectMatching α) (hα : Fintype.card α = 2 * n)

@[simp]
theorem parts_cosetType (g : Perm α) :
    (D.cosetType hα g).parts = unionCycleType D (congr g D) := by
  rw [cosetType, parts_unionPartition]

/-- The identity has the coset type `(1ⁿ)`. -/
@[simp]
theorem cosetType_one : D.cosetType hα 1 = Nat.Partition.ones n := by
  ext1
  rw [parts_cosetType, Perm.one_def, congr_refl, unionCycleType_self, hα,
    Nat.mul_div_cancel_left n two_pos, Nat.Partition.ones_parts]

/-- A permutation and its inverse have the same coset type. -/
@[simp]
theorem cosetType_inv (g : Perm α) : D.cosetType hα g⁻¹ = D.cosetType hα g := by
  ext1
  rw [parts_cosetType, parts_cosetType, ← unionCycleType_congr g, ← congr_mul, mul_inv_cancel,
    Perm.one_def, congr_refl, unionCycleType_comm]

/-- **The coset type is additive on block permutations**: relative to the matching `D ⊕ E` of
`α ⊕ β`, which pairs points within each summand, the permutation acting by `g` on `α` and by `h` on
`β` has as coset type the union of the coset types of `g` relative to `D` and of `h` relative to
`E`. -/
theorem parts_cosetType_sumCongr {β : Type*} [Fintype β] {m : ℕ} (E : PerfectMatching β)
    (hβ : Fintype.card β = 2 * m) (g : Perm α) (h : Perm β) :
    ((D.sumCongr E).cosetType (n := n + m) (by rw [Fintype.card_sum, hα, hβ, mul_add])
        (Perm.sumCongr g h)).parts =
      (D.cosetType hα g).parts + (E.cosetType hβ h).parts := by
  rw [parts_cosetType, parts_cosetType, parts_cosetType, congr_sumCongr, unionCycleType_sumCongr]

/-- Every partition of `n` is the coset type of a permutation. -/
theorem cosetType_surjective : Function.Surjective (D.cosetType hα) := fun μ ↦ by
  obtain ⟨E, hE⟩ := exists_unionCycleType_eq hα D μ
  obtain ⟨g, rfl⟩ := exists_congr_eq D E
  exact ⟨g, Nat.Partition.ext (by rw [parts_cosetType, hE])⟩

/-- **The coset type classifies the double cosets of the centralizer of a perfect matching.** -/
theorem doubleCosetMk_eq_iff_cosetType_eq {g h : Perm α} :
    DoubleCoset.mk (centralizer {D.val}) (centralizer {D.val}) g =
        DoubleCoset.mk (centralizer {D.val}) (centralizer {D.val}) h ↔
      D.cosetType hα g = D.cosetType hα h := by
  rw [DoubleCoset.eq, Nat.Partition.ext_iff, parts_cosetType, parts_cosetType,
    ← exists_congr_eq_and_congr_eq_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨a, mem_centralizer_iff_congr_eq.1 ha, ?_⟩
    rw [congr_mul, congr_mul, mem_centralizer_iff_congr_eq.1 hb]
  · rintro ⟨a, ha, hgh⟩
    rw [← congr_mul, congr_eq_congr_iff] at hgh
    exact ⟨a, mem_centralizer_iff_congr_eq.2 ha, _, hgh, by group⟩

/-- A permutation lies in the double coset of `g` exactly when it has the coset type of `g`. -/
theorem mem_doubleCoset_centralizer_iff {g h : Perm α} :
    h ∈ DoubleCoset.doubleCoset g (centralizer {D.val} : Set (Perm α)) (centralizer {D.val}) ↔
      D.cosetType hα h = D.cosetType hα g := by
  rw [eq_comm, ← D.doubleCosetMk_eq_iff_cosetType_eq hα, DoubleCoset.eq,
    DoubleCoset.mem_doubleCoset]
  simp only [SetLike.mem_coe]

/-- The coset type is invariant under left and right multiplication by elements of the centralizer
of the matching. -/
theorem biInvariant_cosetType : (centralizer {D.val}).BiInvariant (D.cosetType hα) :=
  biInvariant_iff.2 fun a b _ ↦ (D.mem_doubleCoset_centralizer_iff hα).1
    (DoubleCoset.mem_doubleCoset.2 ⟨a, a.property, b, b.property, rfl⟩)

/-- A function is bi-invariant under the centralizer of the matching exactly when it depends only on
the coset type. -/
theorem biInvariant_iff_factorsThrough_cosetType {β : Type*} {f : Perm α → β} :
    (centralizer {D.val}).BiInvariant f ↔ Function.FactorsThrough f (D.cosetType hα) := by
  refine ⟨fun hf g h hgh ↦ ?_, fun hf ↦ biInvariant_iff.2 fun a b x ↦
    hf (biInvariant_iff.1 (D.biInvariant_cosetType hα) a b x)⟩
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    DoubleCoset.mem_doubleCoset.1 ((D.mem_doubleCoset_centralizer_iff hα).2 hgh)
  exact biInvariant_iff.1 hf ⟨a, ha⟩ ⟨b, hb⟩ h

omit [Fintype α] in
/-- A function that is bi-invariant under the centralizer of a perfect matching takes the same value
at a permutation and at its inverse. -/
theorem apply_inv_of_biInvariant_centralizer [Finite α] {β : Type*} {f : Perm α → β}
    (hf : (centralizer {D.val}).BiInvariant f) (g : Perm α) : f g⁻¹ = f g := by
  have := Fintype.ofFinite α
  have hα : Fintype.card α = 2 * (unionCycleType D D).sum := (two_mul_sum_unionCycleType D D).symm
  exact (D.biInvariant_iff_factorsThrough_cosetType hα).1 hf (D.cosetType_inv hα g)

/-- **The double cosets of the centralizer of a perfect matching of `2 n` points are the partitions
of `n`**, through the coset type. -/
noncomputable def doubleCosetEquivPartition :
    DoubleCoset.Quotient (centralizer {D.val} : Set (Perm α)) (centralizer {D.val}) ≃
      n.Partition :=
  Equiv.ofBijective
    (Quotient.lift (D.cosetType hα) fun _ _ h ↦
      (D.doubleCosetMk_eq_iff_cosetType_eq hα).1 (Quotient.sound h))
    ⟨by rintro ⟨g⟩ ⟨h⟩ hgh; exact (D.doubleCosetMk_eq_iff_cosetType_eq hα).2 hgh,
      fun μ ↦ (D.cosetType_surjective hα μ).elim fun g hg ↦ ⟨DoubleCoset.mk _ _ g, hg⟩⟩

@[simp]
theorem doubleCosetEquivPartition_mk (g : Perm α) :
    D.doubleCosetEquivPartition hα (DoubleCoset.mk _ _ g) = D.cosetType hα g := (rfl)

include hα in
/-- The centralizer of a perfect matching of `2 n` points has as many double cosets as there are
partitions of `n`. -/
theorem card_doubleCosetQuotient_centralizer :
    Nat.card (DoubleCoset.Quotient (centralizer {D.val} : Set (Perm α)) (centralizer {D.val})) =
      Nat.card n.Partition :=
  Nat.card_congr (D.doubleCosetEquivPartition hα)

/-! ### The Gelfand pair -/

/-- **The centralizer of a perfect matching is a Gelfand subgroup** of the group of permutations,
over every commutative semiring. For `2 n` points this is the pair `(S_{2 n}, H_n)`. -/
theorem isGelfandPair_centralizer {k : Type*} [CommSemiring k] [DecidableEq α] :
    (centralizer {D.val}).IsGelfandPair k := by
  refine gelfand_trick _ fun g ↦ ?_
  have hα : Fintype.card α = 2 * (unionCycleType D D).sum := (two_mul_sum_unionCycleType D D).symm
  obtain ⟨a, ha, b, hb, h⟩ := DoubleCoset.eq.1
    ((D.doubleCosetMk_eq_iff_cosetType_eq hα).2 (D.cosetType_inv hα g).symm)
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩

/-! ### The sizes of the double cosets -/

/-- **The number of left cosets in a double coset.** Let `K` be the centralizer of a perfect
matching of `2 n` points. If the coset type `μ` of `g` has `ℓ` parts, then `K g K` is the union of
`2 ^ n * n ! / (2 ^ ℓ * z_μ)` left cosets of `K`, which form the `K`-orbit of the coset of `g`. -/
theorem card_orbit_centralizer_mul_two_pow_mul_zPart (g : Perm α) :
    Nat.card (MulAction.orbit (centralizer {D.val}) (g : Perm α ⧸ centralizer {D.val})) *
      (2 ^ Multiset.card (D.cosetType hα g).parts * zPart (D.cosetType hα g)) = 2 ^ n * n ! := by
  rw [← card_subtype_unionCycleType_eq_parts_mul_two_pow_mul_zPart hα D (D.cosetType hα g)]
  congr 1
  refine Nat.card_congr (D.quotientCentralizerEquiv.subtypeEquiv fun q ↦ ?_)
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← Set.mem_preimage, preimage_orbit_eq_doubleCoset, D.mem_doubleCoset_centralizer_iff hα,
    Nat.Partition.ext_iff, parts_cosetType, quotientCentralizerEquiv_mk]

/-- **The size of a double coset.** Let `K` be the centralizer of a perfect matching of `2 n`
points. If the coset type `μ` of `g` has `ℓ` parts, then `K g K` has
`(2 ^ n * n !) ^ 2 / (2 ^ ℓ * z_μ)` elements. -/
theorem card_doubleCoset_centralizer_mul_two_pow_mul_zPart (g : Perm α) :
    Nat.card (DoubleCoset.doubleCoset g (centralizer {D.val} : Set (Perm α))
        (centralizer {D.val})) *
      (2 ^ Multiset.card (D.cosetType hα g).parts * zPart (D.cosetType hα g)) =
        (2 ^ n * n !) ^ 2 := by
  rw [← preimage_orbit_eq_doubleCoset,
    Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet _ _), Nat.card_prod, mul_assoc,
    D.card_orbit_centralizer_mul_two_pow_mul_zPart hα, D.card_centralizer hα, sq]

/-- There are as many permutations with the coset type of `g` as elements in the double coset of
`g`. -/
theorem card_subtype_cosetType_eq_card_doubleCoset (g : Perm α) :
    Nat.card {h : Perm α // D.cosetType hα h = D.cosetType hα g} =
      Nat.card (DoubleCoset.doubleCoset g (centralizer {D.val} : Set (Perm α))
        (centralizer {D.val})) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ (D.mem_doubleCoset_centralizer_iff hα).symm)

/-- **The number of permutations with a given coset type.** There are
`(2 ^ n * n !) ^ 2 / (2 ^ ℓ * z_μ)` permutations of `2 n` points whose coset type is the partition
`μ` of `n` with `ℓ` parts. -/
theorem card_subtype_cosetType_eq_mul_two_pow_mul_zPart (μ : n.Partition) :
    Nat.card {g : Perm α // D.cosetType hα g = μ} * (2 ^ Multiset.card μ.parts * zPart μ) =
      (2 ^ n * n !) ^ 2 := by
  obtain ⟨g, rfl⟩ := D.cosetType_surjective hα μ
  rw [D.card_subtype_cosetType_eq_card_doubleCoset hα,
    D.card_doubleCoset_centralizer_mul_two_pow_mul_zPart hα]

end TauCeti.PerfectMatching
