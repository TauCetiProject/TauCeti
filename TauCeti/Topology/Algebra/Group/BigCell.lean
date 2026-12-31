/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.GroupTheory.Coset.InvPreimage
import TauCeti.Topology.Algebra.Group.Quotient.RightRel

/-!
# Open big cells of topological groups

Let `P` be a subgroup of a topological group `G`, `N` a subgroup of `P` and `w` an element of `G`.
The set `P w N` is an *open big cell* complementary to `P` if `(p, n) ↦ p * w * n` is a
homeomorphism of `P × N` onto the open set `G \ P`. The example is `GL₂` over a topological field,
with `P` the upper triangular matrices, `N` the unipotent ones and `w` the Weyl element. In general
this is the Bruhat decomposition `G = P ⊔ P w N` of a group with a Borel subgroup `P` and a Weyl
group of order two.

## Main definitions

* `Subgroup.IsBigCell`: the pair `(N, w)` gives an open big cell complementary to `P`.

## Main results

* `Subgroup.IsBigCell.isClosed`: the subgroup `P` is closed.
* `Subgroup.IsBigCell.isOpenEmbedding_mk`: `n ↦ (w * n)⁻¹ P` is an open embedding of `N` in `G ⧸ P`.
-/

public section

open Topology

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The set `P w N` is an **open big cell** complementary to `P`: the subgroup `N` of `P` and the
element `w` are such that `(p, n) ↦ p * w * n` is a homeomorphism of `P × N` onto the open set
`G \ P`. -/
structure IsBigCell (P N : Subgroup G) (w : G) : Prop where
  /-- The subgroup `N` is contained in `P`. -/
  le : N ≤ P
  /-- The multiplication map `(p, n) ↦ p * w * n` is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding fun x : P × N ↦ (x.1 : G) * w * x.2
  /-- The big cell is the complement of `P`. -/
  range_eq : Set.range (fun x : P × N ↦ (x.1 : G) * w * x.2) = (P : Set G)ᶜ

namespace IsBigCell

variable {P N : Subgroup G} {w : G} (h : P.IsBigCell N w)

include h

/-- The elements of the big cell are not in `P`. -/
theorem mul_mul_notMem (p : P) (n : N) : (p : G) * w * n ∉ P :=
  h.range_eq.le ⟨(p, n), rfl⟩

/-- Every element outside `P` is in the big cell. -/
theorem exists_eq_of_notMem {g : G} (hg : g ∉ P) : ∃ (p : P) (n : N), (p : G) * w * n = g :=
  let ⟨y, hy⟩ := h.range_eq.ge hg
  ⟨y.1, y.2, hy⟩

/-- A subgroup with a complementary open big cell is closed. -/
theorem isClosed : IsClosed (P : Set G) :=
  isOpen_compl_iff.1 (h.range_eq ▸ h.isOpenEmbedding.isOpen_range)

/-- The map `n ↦ (w * n)⁻¹ P` is an open embedding of `N` in `G ⧸ P`. -/
theorem isOpenEmbedding_mk [IsTopologicalGroup G] :
    IsOpenEmbedding fun n : N ↦ (((w * n : G)⁻¹ : G) : G ⧸ P) := by
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact QuotientGroup.continuous_mk.comp (by fun_prop)
  · intro n n' hn
    have hmem := QuotientGroup.mk_inv_eq_mk_inv_iff.1 hn
    have := @h.isOpenEmbedding.injective (1, n) (⟨_, hmem⟩, n') (by simp [mul_assoc])
    exact congrArg Prod.snd this
  · intro V hV
    have h₁ := (QuotientGroup.isOpenQuotientMap_mk_inv (K := P)).isOpenMap _
      (h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod hV))
    convert h₁ using 1
    ext q
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨w * n, ⟨(1, n), ⟨trivial, hn⟩, by simp⟩, rfl⟩
    · rintro ⟨_, ⟨⟨p, n⟩, ⟨-, hn⟩, rfl⟩, rfl⟩
      exact ⟨n, hn, QuotientGroup.mk_inv_eq_mk_inv_iff.2 (by simp [mul_assoc])⟩

/-- For an open subgroup `U` of `N`, `(p, u) ↦ p w u` is an open embedding of `P × U`. -/
theorem isOpenEmbedding_of_isOpen {U : Subgroup G} (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) :
    IsOpenEmbedding fun x : P × U ↦ (x.1 : G) * w * x.2 :=
  h.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap (.inclusion hUN ho))

end IsBigCell

end Subgroup
