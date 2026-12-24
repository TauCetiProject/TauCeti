/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Open quotients of topological groups

Let `f : G → H` be a homomorphism which is an open quotient map (`IsOpenQuotientMap`): it is
surjective, continuous and open, so `H` carries the quotient topology of `G`. If `G` is a
topological group, then so is `H` (`IsOpenQuotientMap.isTopologicalGroup`), since the composites
of multiplication and inversion on `H` with the open quotient maps `f × f` and `f` are continuous.
This is the counterpart for groups of `IsOpenQuotientMap.isTopologicalRing`. Every surjective
homomorphism out of a topological group is an open quotient map for the topology it coinduces on
its target, by Mathlib's `MonoidHom.isOpenQuotientMap_of_isQuotientMap`.

## Main results

* `MonoidHom.isOpenMap_of_isQuotientMap`, `AddMonoidHom.isOpenMap_of_isQuotientMap`: a homomorphism
  which is a quotient map is open, if the multiplication of its domain is separately continuous.
* `IsOpenQuotientMap.isTopologicalGroup`, `IsOpenQuotientMap.isTopologicalAddGroup`: the target
  of an open quotient homomorphism out of a topological group is a topological group.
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
  -- The preimage of `f '' U` is the union of the translates of `U` by the kernel.
  have h : f ⁻¹' (f '' U) = ⋃ k ∈ f.ker, (fun x ↦ x * k) ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, MonoidHom.mem_ker, exists_prop]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨x⁻¹ * y, by rw [map_mul, map_inv, hyx, inv_mul_cancel], by rwa [mul_inv_cancel_left]⟩
    · rintro ⟨k, hk, hxk⟩
      exact ⟨x * k, hxk, by rw [map_mul, hk, mul_one]⟩
  rw [← hf.isOpen_preimage, h]
  exact isOpen_biUnion fun k _ ↦ hU.preimage (continuous_mul_const k)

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

/-- For a homomorphism `f` that is an open quotient map, the product of a set `s` with the kernel
of `f` is dense exactly when the image of `s` is dense. -/
@[to_additive /-- For a homomorphism `f` of additive groups that is an open
quotient map, the sum of a set `s` with the kernel of `f` is dense exactly when the image of `s` is
dense. -/]
theorem IsOpenQuotientMap.dense_mul_ker_iff {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] {f : G →* H} (hf : IsOpenQuotientMap f) (s : Set G) :
    Dense (s * (f.ker : Set G)) ↔ Dense (f '' s) := by
  have h : s * (f.ker : Set G) = f ⁻¹' (f '' s) := by
    ext x
    simp only [Set.mem_mul, SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, by rw [map_mul, hb, mul_one]⟩
    · rintro ⟨a, ha, hax⟩
      exact ⟨a, ha, a⁻¹ * x, by rw [map_mul, map_inv, hax, inv_mul_cancel],
        mul_inv_cancel_left a x⟩
  rw [h, hf.dense_preimage_iff]
