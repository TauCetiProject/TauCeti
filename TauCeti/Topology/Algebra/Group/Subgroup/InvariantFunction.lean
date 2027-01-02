/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Continuous functions invariant under the closure of a subgroup

Let `F` be a continuous function on a topological group that is invariant under left multiplication
by a subgroup `K` and under right multiplication by a normal subgroup `S`. Then `F` is invariant
under left multiplication by `K ⊔ S`, hence by its topological closure. So it is invariant, on both
sides, under each normal subgroup in this closure. The target of `F` only has to be a T0 space.

## Main results

* `Subgroup.apply_mul_eq_of_le_topologicalClosure_sup`,
  `AddSubgroup.apply_add_eq_of_le_topologicalClosure_sup`: invariance under right multiplication by
  the normal subgroups in the closure of `K ⊔ S`.
-/

public section

namespace Subgroup

/-- Let `F` be a continuous function that is invariant under left multiplication by `K` and under
right multiplication by the normal subgroup `S`. Then it is invariant under right multiplication by
each normal subgroup in the closure of `K ⊔ S`. -/
@[to_additive /-- Let `F` be a continuous function that is invariant under left addition of `K` and
under right addition of the normal subgroup `S`. Then it is invariant under right addition of each
normal subgroup in the closure of `K ⊔ S`. -/]
theorem apply_mul_eq_of_le_topologicalClosure_sup {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [T0Space X] {K S N : Subgroup G} [S.Normal]
    [N.Normal] (hN : N ≤ (K ⊔ S).topologicalClosure) {F : G → X} (hF : Continuous F)
    (hK : ∀ k ∈ K, ∀ x, F (k * x) = F x) (hS : ∀ s ∈ S, ∀ x, F (x * s) = F x) {y : G}
    (hy : y ∈ N) (x : G) : F (x * y) = F x := by
  have hKS (z : G) (hz : z ∈ K ⊔ S) (x : G) : F (z * x) = F x := by
    obtain ⟨k, hk, s, hs, rfl⟩ := mem_sup_of_normal_right.1 hz
    rw [mul_assoc, hK k hk]
    simpa [mul_assoc] using hS _ (‹S.Normal›.conj_mem' s hs x) x
  have hN' (z : G) (hz : z ∈ N) (x : G) : F x ⤳ F (z * x) :=
    specializes_iff_mem_closure.2 <| map_mem_closure (f := fun w ↦ F (w * x))
      (hF.comp (continuous_mul_const x)) (hN hz) fun w hw ↦ hKS w hw x
  -- This for an element of `N` and for its inverse gives equality.
  have hz := ‹N.Normal›.conj_mem y hy x
  have h₁ : F (x * y) ⤳ F x := by simpa [mul_assoc] using hN' _ (inv_mem hz) (x * y)
  have h₂ : F x ⤳ F (x * y) := by simpa using hN' _ hz x
  exact (h₁.antisymm h₂).eq

end Subgroup
