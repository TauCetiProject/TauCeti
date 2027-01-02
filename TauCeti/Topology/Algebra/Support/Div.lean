/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Quotients of a compact set by the support of a function

On a topological group, the quotients `x / t` of the points `x` of a compact set by the points `t`
of the support of a compactly supported function stay in a closed compact set. For the additive
version, this says that a convolution `∫ f t * g (x - t)` with a compactly supported `f`, observed
on a compact set, only involves the values of `g` on a compact set.

## Main results

* `HasCompactMulSupport.exists_isCompact_forall_div_mem` and its additive version
  `HasCompactSupport.exists_isCompact_forall_sub_mem`.
-/

public section

open Set

/-- On a topological group, the quotients of the points of a compact set by the points of the
support of a compactly supported function lie in a closed compact set. -/
@[to_additive /-- On a topological additive group, the differences of the points of a compact set
and the points of the support of a compactly supported function lie in a closed compact set. -/]
theorem HasCompactMulSupport.exists_isCompact_forall_div_mem {G M : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [One M] {f : G → M} (hf : HasCompactMulSupport f)
    {W : Set G} (hW : IsCompact W) :
    ∃ S : Set G, IsCompact S ∧ IsClosed S ∧ ∀ x ∈ W, ∀ t ∈ Function.mulSupport f, x / t ∈ S :=
  ⟨closure ((fun z : G × G ↦ z.1 / z.2) '' W ×ˢ mulTSupport f),
    ((hW.prod hf.isCompact).image continuous_div').closure, isClosed_closure,
    fun _ hx _ ht ↦
      subset_closure (mem_image_of_mem _ (mk_mem_prod hx (subset_mulTSupport f ht)))⟩
