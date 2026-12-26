/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import TauCeti.Algebra.Group.Subgroup.Ker

/-!
# Open quotients of topological groups

Let `f : G → H` be a homomorphism which is an open quotient map (`IsOpenQuotientMap`): it is
surjective, continuous and open, so `H` carries the quotient topology of `G`. If `G` is a
topological group, then so is `H` (`IsOpenQuotientMap.isTopologicalGroup`), since the composites
of multiplication and inversion on `H` with the open quotient maps `f × f` and `f` are continuous.
This is the counterpart for groups of `IsOpenQuotientMap.isTopologicalRing`. Separate continuity of
multiplication descends along any quotient map that is multiplicative
(`Topology.IsQuotientMap.separatelyContinuousMul`). Every surjective
homomorphism out of a topological group is an open quotient map for the topology it coinduces on
its target, by Mathlib's `MonoidHom.isOpenQuotientMap_of_isQuotientMap`.

## Main results

* `MonoidHom.isOpenMap_of_isQuotientMap`, `AddMonoidHom.isOpenMap_of_isQuotientMap`: a homomorphism
  which is a quotient map is open, if the multiplication of its domain is separately continuous.
* `IsOpenQuotientMap.isTopologicalGroup`, `IsOpenQuotientMap.isTopologicalAddGroup`: the target
  of an open quotient homomorphism out of a topological group is a topological group.
* `Topology.IsQuotientMap.separatelyContinuousMul`,
  `Topology.IsQuotientMap.separatelyContinuousAdd`: the target of a multiplicative quotient map has
  separately continuous multiplication if the source does.
* `IsOpenQuotientMap.dense_mul_ker_iff`, `IsOpenQuotientMap.dense_add_ker_iff`: the product of a
  set with the kernel of an open quotient homomorphism is dense exactly when the image of the set
  is dense.
-/

public section

open scoped Pointwise

/-- A homomorphism which is a quotient map is open. Mathlib's
`MonoidHom.isOpenQuotientMap_of_isQuotientMap` needs a jointly continuous multiplication; here it is
only separately continuous. -/
@[to_additive /-- A homomorphism of additive groups which is a quotient map is open. Mathlib's
`AddMonoidHom.isOpenQuotientMap_of_isQuotientMap` needs a jointly continuous addition; here it is
only separately continuous. -/]
theorem MonoidHom.isOpenMap_of_isQuotientMap {G H : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [Group H] [TopologicalSpace H] {f : G →* H}
    (hf : Topology.IsQuotientMap f) : IsOpenMap f := fun U hU ↦ by
  rw [← hf.isOpen_preimage, MonoidHom.preimage_image_eq_mul_ker]
  exact IsOpen.mul_right hU

/-- **An open quotient of a topological group is a topological group.** If `f : G → H` is a
homomorphism that is an open quotient map and `G` is a topological group, then multiplication and
inversion on `H` are continuous, because their composites with the open quotient map `f × f`
(resp. `f`) are continuous. -/
@[to_additive /-- **An open quotient of a topological additive group is a topological additive
group.** If `f : G → H` is an additive homomorphism that is an open quotient map and `G` is a
topological additive group, then addition and negation on `H` are continuous, because their
composites with the open quotient map `f × f` (resp. `f`) are continuous. -/]
theorem IsOpenQuotientMap.isTopologicalGroup {F G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [FunLike F G H] [MonoidHomClass F G H]
    {f : F} (hf : IsOpenQuotientMap f) : IsTopologicalGroup H := by
  have hmul : Continuous fun p : H × H ↦ p.1 * p.2 := by
    rw [← (hf.prodMap hf).continuous_comp_iff]
    exact hf.continuous.comp (continuous_fst.mul continuous_snd) |>.congr fun p ↦ by simp
  have hinv : Continuous fun h : H ↦ h⁻¹ := by
    rw [← hf.continuous_comp_iff]
    exact hf.continuous.comp continuous_inv |>.congr fun p ↦ by simp
  have : ContinuousMul H := ⟨hmul⟩
  have : ContinuousInv H := ⟨hinv⟩
  exact {}

/-- If `f : M → N` is multiplicative and a quotient map, and multiplication on `M` is separately
continuous, then so is multiplication on `N`. -/
@[to_additive /-- If `f : M → N` is additive and a quotient map, and addition on `M` is separately
continuous, then so is addition on `N`. -/]
theorem Topology.IsQuotientMap.separatelyContinuousMul {F M N : Type*} [Mul M] [Mul N]
    [FunLike F M N] [MulHomClass F M N] [TopologicalSpace M] [TopologicalSpace N]
    [SeparatelyContinuousMul M] {f : F} (hf : IsQuotientMap f) : SeparatelyContinuousMul N where
  continuous_const_mul {n} := by
    obtain ⟨m, rfl⟩ := hf.surjective n
    exact hf.continuous_iff.2 ((hf.continuous.comp (continuous_const_mul m)).congr
      fun x ↦ map_mul f m x)
  continuous_mul_const {n} := by
    obtain ⟨m, rfl⟩ := hf.surjective n
    exact hf.continuous_iff.2 ((hf.continuous.comp (continuous_mul_const m)).congr
      fun x ↦ map_mul f x m)

/-- For a homomorphism `f` that is an open quotient map, the product of a set `s` with the kernel
of `f` is dense exactly when the image of `s` is dense. -/
@[to_additive /-- For a homomorphism `f` of additive groups that is an open
quotient map, the sum of a set `s` with the kernel of `f` is dense exactly when the image of `s` is
dense. -/]
theorem IsOpenQuotientMap.dense_mul_ker_iff {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] {f : G →* H} (hf : IsOpenQuotientMap f) (s : Set G) :
    Dense (s * (f.ker : Set G)) ↔ Dense (f '' s) := by
  rw [← MonoidHom.preimage_image_eq_mul_ker, hf.dense_preimage_iff]
