/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.PartitionOfUnity
import Mathlib.Algebra.Module.BigOperators

/-!
# Pointwise sums over the finite support of a partition of unity

Two facts about the finite set `ρ.finsupport x` of indices whose function does not vanish at `x`,
for a partition of unity `ρ`: every such index `i` has `x ∈ U i` for any cover `U` to which `ρ` is
subordinate (`PartitionOfUnity.IsSubordinate.mem_of_mem_finsupport`), and a weighted sum
`∑ i ∈ ρ.finsupport x, ρ i x • w i` whose summands `w i` all equal `v` is `v`
(`PartitionOfUnity.sum_finsupport_smul_eq_of_forall_eq`). Together they collapse the
partition-of-unity sums that glue local constructions over the members of a cover. Over a compact
set `C`, the finitely many functions whose supports meet `C` already sum to one on `C`
(`PartitionOfUnity.sum_finite_inter_compact_eq_one`).
-/

public section

open Set

namespace PartitionOfUnity

variable {ι X : Type*} [TopologicalSpace X] {s : Set X} {ρ : PartitionOfUnity ι X s} {x : X}

/-- If `ρ` is subordinate to `U` and `ρ i` does not vanish at `x`, then `x ∈ U i`. -/
theorem IsSubordinate.mem_of_mem_finsupport {U : ι → Set X} (hρ : ρ.IsSubordinate U) {i : ι}
    (hi : i ∈ ρ.finsupport x) : x ∈ U i :=
  hρ i (subset_tsupport _ ((ρ.mem_finsupport x).1 hi))

/-- At a point `x ∈ s`, a weighted sum `∑ i ∈ ρ.finsupport x, ρ i x • w i` whose summands with
`ρ i x ≠ 0` all equal `v` is `v`. -/
theorem sum_finsupport_smul_eq_of_forall_eq {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (hx : x ∈ s) {w : ι → A} {v : A} (hw : ∀ i ∈ ρ.finsupport x, w i = v) :
    ∑ i ∈ ρ.finsupport x, ρ i x • w i = v := by
  rw [Finset.sum_congr rfl fun i hi ↦ congrArg (ρ i x • ·) (hw i hi), ← Finset.sum_smul,
    ρ.sum_finsupport hx, one_smul]

/-- At a point `x ∈ s` of a compact set `C`, the functions of `ρ` whose supports meet `C`, finitely
many by local finiteness, sum to one. -/
theorem sum_finite_inter_compact_eq_one {C : Set X} (hC : IsCompact C) (hxs : x ∈ s)
    (hxC : x ∈ C) :
    ∑ i ∈ (ρ.locallyFinite.finite_nonempty_inter_compact hC).toFinset, ρ i x = 1 :=
  ρ.sum_finsupport' hxs fun i hi ↦ by
    simp only [PartitionOfUnity.mem_finsupport, Function.mem_support] at hi
    simp only [Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨x, hi, hxC⟩

end PartitionOfUnity
