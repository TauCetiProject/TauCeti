/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Continuous multilinear maps out of compact modules and open submodules

Let `c` be a continuous multilinear map out of a product of compact modules and let `V` be an open
submodule of its target. In each slot `i` there is an open submodule `U` such that `c v ∈ V` as soon
as `v i ∈ U`, whatever the other arguments are. So modulo `V` the map `c` depends only on the
classes of its arguments modulo open submodules.

## Main results

* `ContinuousMultilinearMap.exists_isOpen_forall_apply_mem`: the statement for one slot.
-/

public section

open Filter Topology

namespace ContinuousMultilinearMap

variable {R ι N : Type*} {M : ι → Type*} [Semiring R] [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)] [∀ i, TopologicalSpace (M i)] [AddCommMonoid N] [Module R N]
  [TopologicalSpace N]

/-- Let `c` be a continuous multilinear map on a product of compact modules, let `V` be an open
submodule of the target, and let `i` be one of the slots. Then there is an open submodule `U` of
`M i` such that `c v ∈ V` whenever `v i ∈ U`. No compatibility of the topology of `M i` with its
algebraic structure is needed. -/
theorem exists_isOpen_forall_apply_mem [∀ i, CompactSpace (M i)]
    (c : ContinuousMultilinearMap R M N) {V : Submodule R N} (hV : IsOpen (V : Set N)) (i : ι) :
    ∃ U : Submodule R (M i), IsOpen (U : Set (M i)) ∧ ∀ v, v i ∈ U → c v ∈ V := by
  classical
  let U : Submodule R (M i) :=
    { carrier := {a | ∀ v, c (Function.update v i a) ∈ V}
      add_mem' := fun ha hb v ↦ by
        rw [c.map_update_add]; exact V.add_mem (ha v) (hb v)
      zero_mem' := fun v ↦ by
        rw [c.map_coord_zero i (Function.update_self ..)]; exact V.zero_mem
      smul_mem' := fun r a ha v ↦ by
        rw [c.map_update_smul]; exact V.smul_mem r (ha v) }
  have hU (a : M i) : a ∈ U ↔ ∀ v, c (Function.update v i a) ∈ V := Iff.rfl
  refine ⟨U, ?_, fun v hv ↦ ?_⟩
  · -- For each `a` in the set, the tube lemma applies to the compact space of the tuples `v`.
    refine isOpen_iff_mem_nhds.2 fun a ha ↦ ?_
    have hc : Continuous fun q : M i × ∀ j, M j ↦ c (Function.update q.2 i q.1) :=
      c.cont.comp (continuous_snd.update i continuous_fst)
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := a)
      (P := fun a v ↦ c (Function.update v i a) ∈ V) fun v _ ↦
        hc.continuousAt.eventually_mem (hV.mem_nhds ((hU a).1 ha v))
    filter_upwards [this] with b hb
    exact (hU b).2 fun v ↦ hb v (Set.mem_univ v)
  · simpa using (hU _).1 hv v

end ContinuousMultilinearMap
