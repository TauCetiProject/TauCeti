/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
import TauCeti.Topology.Algebra.UniformRing

/-!
# Products of totally bounded sets in a topological ring

In a topological ring with the uniform structure of its additive group, the pointwise product of
two totally bounded sets is totally bounded (`TotallyBounded.mul_of_isTopologicalRing`), and so is
the range of the product of two families with totally bounded ranges
(`TotallyBounded.range_mul_of_isTopologicalRing`).
Multiplication is not uniformly continuous in general, so this does not follow from the
corresponding statement for images under uniformly continuous maps. The ring need not be complete,
unital or associative.
-/

public section

open Set UniformSpace
open scoped Pointwise

/-- In a topological ring with the uniform structure of its additive group, the pointwise product
of two totally bounded sets is totally bounded. -/
theorem TotallyBounded.mul_of_isTopologicalRing {R : Type*} [NonUnitalNonAssocRing R]
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] {s t : Set R}
    (hs : TotallyBounded s) (ht : TotallyBounded t) : TotallyBounded (s * t) := by
  -- In the completion the closures of `s` and `t` are compact, and so is their product.
  have hcoe := Completion.isUniformInducing_coe R
  rw [← totallyBounded_image_iff hcoe] at hs ht ⊢
  refine ((hs.closure.isCompact_of_isClosed isClosed_closure).mul
    (ht.closure.isCompact_of_isClosed isClosed_closure)).totallyBounded.subset ?_
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  rw [Completion.coe_mul']
  exact mul_mem_mul (subset_closure (mem_image_of_mem _ ha))
    (subset_closure (mem_image_of_mem _ hb))

/-- In a topological ring with the uniform structure of its additive group, the pointwise product
of two families with totally bounded ranges has totally bounded range. -/
theorem TotallyBounded.range_mul_of_isTopologicalRing {ι R : Type*} [NonUnitalNonAssocRing R]
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] {f g : ι → R}
    (hf : TotallyBounded (range f)) (hg : TotallyBounded (range g)) :
    TotallyBounded (range fun i => f i * g i) :=
  (hf.mul_of_isTopologicalRing hg).subset <|
    range_subset_iff.2 fun i => mul_mem_mul (mem_range_self i) (mem_range_self i)
