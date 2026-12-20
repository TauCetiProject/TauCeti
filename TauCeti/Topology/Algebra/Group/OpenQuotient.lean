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

* `IsOpenQuotientMap.isTopologicalGroup`, `IsOpenQuotientMap.isTopologicalAddGroup`: the target
  of an open quotient homomorphism out of a topological group is a topological group.
-/

public section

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
