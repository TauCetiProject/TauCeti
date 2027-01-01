/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.GroupTheory.GroupAction.TwoTransitive.DoubleCoset
import TauCeti.Topology.Algebra.Group.Quotient.RightRel
import TauCeti.Topology.Algebra.GroupAction.SliceChart

/-!
# Open big cells of topological groups

Let `P` and `N` be subgroups of a topological group `G` and `w` an element of `G`. The set `P w N`
is an *open big cell* complementary to `P` if `(p, n) ↦ p * w * n` is a homeomorphism of `P × N`
onto the open set `G \ P`. The example is `GL₂` over a Hausdorff topological field, with `P` the
upper triangular matrices, `N` the upper unitriangular ones and `w` the Weyl element. In general
this is the Bruhat decomposition `G = P ⊔ P w N` of a group with a Borel subgroup `P` and a Weyl
group of order two.

## Main definitions

* `Subgroup.HasOpenBigCell`: the subgroup `P` has the complementary open big cell `P w N`.

## Main results

* `Subgroup.HasOpenBigCell.mem_or_mem_doubleCoset`: `G` is the union of `P` and `P w N`.
* `Subgroup.HasOpenBigCell.mul_mul_inj`: the factorization `p * w * n` is unique.
* `Subgroup.HasOpenBigCell.le`: the subgroup `N` is contained in `P`.
* `Subgroup.HasOpenBigCell.isClosed`, `Subgroup.HasOpenBigCell.t2Space`: the subgroup `P` is closed,
  and `N` is Hausdorff.
* `Subgroup.HasOpenBigCell.isOpenEmbedding_mk_inv`: `n ↦ (w * n)⁻¹ P` is an open embedding of `N` in
  `G ⧸ P`.
* `Subgroup.HasOpenBigCell.orbit_mk_inv_eq_compl`: the orbit of `w⁻¹ P` under `N` is the complement
  of the base point `P`.
-/

public section

open Topology

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The subgroup `P` **has the open big cell** `P w N` as its complement: the subgroup `N` and the
element `w` are such that `(p, n) ↦ p * w * n` is a homeomorphism of `P × N` onto the open set
`G \ P`. -/
structure HasOpenBigCell (P N : Subgroup G) (w : G) : Prop where
  /-- The multiplication map `(p, n) ↦ p * w * n` is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding fun x : P × N ↦ (x.1 : G) * w * x.2
  /-- The big cell is the complement of `P`. -/
  range_eq : Set.range (fun x : P × N ↦ (x.1 : G) * w * x.2) = (P : Set G)ᶜ

namespace HasOpenBigCell

variable {P N : Subgroup G} {w : G} (h : P.HasOpenBigCell N w)

include h

/-- The elements of the big cell are not in `P`. -/
theorem mul_mul_notMem (p : P) (n : N) : (p : G) * w * n ∉ P :=
  h.range_eq.le ⟨(p, n), rfl⟩

/-- Every element outside `P` is in the big cell. -/
theorem exists_eq_of_notMem {g : G} (hg : g ∉ P) : ∃ (p : P) (n : N), (p : G) * w * n = g :=
  let ⟨y, hy⟩ := h.range_eq.ge hg
  ⟨y.1, y.2, hy⟩

/-- The group `G` is the union of `P` and the double coset `P w N`. -/
theorem mem_or_mem_doubleCoset (g : G) :
    g ∈ P ∨ g ∈ DoubleCoset.doubleCoset w (P : Set G) (N : Set G) :=
  or_iff_not_imp_left.2 fun hg ↦
    let ⟨p, n, hpn⟩ := h.exists_eq_of_notMem hg
    DoubleCoset.mem_doubleCoset.2 ⟨p, p.property, n, n.property, hpn.symm⟩

/-- **The factorization on the big cell is unique.** -/
theorem mul_mul_inj {p p' : P} {n n' : N} : (p : G) * w * n = p' * w * n' ↔ p = p' ∧ n = n' :=
  h.isOpenEmbedding.injective.eq_iff (a := (p, n)) (b := (p', n')) |>.trans Prod.mk_inj

/-- The subgroup `N` is contained in `P`, since the complement of `P` is stable under right
multiplication by `N` and does not contain `1`. -/
theorem le : N ≤ P := fun n hn ↦ by
  by_contra hnP
  obtain ⟨p, n', h'⟩ := h.exists_eq_of_notMem (mt P.inv_mem_iff.1 hnP)
  refine h.mul_mul_notMem p (n' * ⟨n, hn⟩) ?_
  rw [Subgroup.coe_mul, ← mul_assoc, h', inv_mul_cancel]
  exact P.one_mem

/-- A subgroup with a complementary open big cell is closed. -/
theorem isClosed : IsClosed (P : Set G) :=
  isOpen_compl_iff.1 (h.range_eq ▸ h.isOpenEmbedding.isOpen_range)

/-- The map `n ↦ (w * n)⁻¹ P` is an open embedding of `N` in `G ⧸ P`. -/
theorem isOpenEmbedding_mk_inv [IsTopologicalGroup G] :
    IsOpenEmbedding fun n : N ↦ (((w * n : G)⁻¹ : G) : G ⧸ P) := by
  have he : IsOpenEmbedding fun x : P × N ↦ x.1 • (w * x.2) := by
    simpa only [Subgroup.smul_def, smul_eq_mul, mul_assoc] using h.isOpenEmbedding
  -- `n ↦ w * n` is a slice for left multiplication by `P`, whose orbits are the right cosets.
  convert (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel P).isOpenEmbedding.comp <|
    (TauCeti.MulAction.isOpenEmbedding_quotientMk_slice (σ := fun n : N ↦ w * (n : G)) isOpen_univ
      he.injective.injOn (he.isLocalHomeomorph.isLocalHomeomorphOn.mono (Set.subset_univ _))).comp
        (Homeomorph.Set.univ N).symm.isOpenEmbedding using 1
  exact funext fun n ↦
    (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel_mk P (w * n : G)).symm

/-- The group `N` is Hausdorff, since it embeds into the quotient of `G` by the closed
subgroup `P`. -/
theorem t2Space [IsTopologicalGroup G] : T2Space N :=
  have : T1Space (G ⧸ P) := QuotientGroup.t1Space_iff.2 h.isClosed
  have : T1Space N := h.isOpenEmbedding_mk_inv.isEmbedding.t1Space
  inferInstance

/-- The cosets other than `P` itself form the orbit of `w⁻¹ P` under `N`. -/
theorem orbit_mk_inv_eq_compl :
    MulAction.orbit N ((w⁻¹ : G) : G ⧸ P) = {((1 : G) : G ⧸ P)}ᶜ :=
  orbit_mk_eq_compl_of_mem_or_mem_doubleCoset h.le
    (fun hw ↦ h.mul_mul_notMem 1 1 (by simpa using hw))
    (mem_or_mem_doubleCoset_inv_of_mem_or_mem_doubleCoset h.mem_or_mem_doubleCoset)

/-- For an open subgroup `U` of `N`, `(p, u) ↦ p w u` is an open embedding of `P × U`. -/
theorem isOpenEmbedding_of_isOpen {U : Subgroup G} (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) :
    IsOpenEmbedding fun x : P × U ↦ (x.1 : G) * w * x.2 :=
  h.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap (.inclusion hUN ho))

end HasOpenBigCell

end Subgroup
