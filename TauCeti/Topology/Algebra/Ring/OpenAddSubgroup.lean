/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Preimages of open additive subgroups under left multiplication

In a ring `R` with continuous multiplication, left multiplication by `t` is a continuous additive
endomorphism, so the preimage `{x | t * x ∈ L}` of an open additive subgroup `L` is again open.
When `t` is a unit this preimage is `t⁻¹ L`, the image of `L` under the homeomorphism
`x ↦ t⁻¹ x`, so it is compact when `L` is.

For instance, for the finite adele ring `𝔸_{K,f}` of a number field and a finite idele `t`, this
sends a compact open subgroup `L` to the compact open subgroup `t⁻¹ L`.

## Main definitions

* `OpenAddSubgroup.comapMulLeft`: the open additive subgroup `{x | t * x ∈ L}`.

## Main results

* `OpenAddSubgroup.mem_comapMulLeft`: membership in `L.comapMulLeft t` is `t * x ∈ L`.
* `OpenAddSubgroup.isCompact_comapMulLeft`: for a unit `t`, `L.comapMulLeft t` is compact when
  `L` is.
-/

public section

namespace OpenAddSubgroup

section NonUnitalNonAssocRing

variable {R : Type*} [NonUnitalNonAssocRing R] [TopologicalSpace R] [ContinuousMul R]

/-- The preimage `{x | t * x ∈ L}` of an open additive subgroup `L` of a topological ring under
left multiplication by `t`, as an open additive subgroup. For a unit `t` it is `t⁻¹ L`. -/
def comapMulLeft (L : OpenAddSubgroup R) (t : R) : OpenAddSubgroup R :=
  L.comap (AddMonoidHom.mulLeft t) (continuous_const_mul t)

@[simp]
theorem mem_comapMulLeft {L : OpenAddSubgroup R} {t x : R} :
    x ∈ L.comapMulLeft t ↔ t * x ∈ L :=
  Iff.rfl

theorem coe_comapMulLeft (L : OpenAddSubgroup R) (t : R) :
    (L.comapMulLeft t : Set R) = (t * ·) ⁻¹' L :=
  Set.ext fun _ ↦ mem_comapMulLeft

end NonUnitalNonAssocRing

variable {R : Type*} [Ring R] [TopologicalSpace R] [ContinuousMul R]

/-- For a unit `t`, the open additive subgroup `t⁻¹ L` is compact when `L` is. -/
theorem isCompact_comapMulLeft (t : Rˣ) {L : OpenAddSubgroup R} (hL : IsCompact (L : Set R)) :
    IsCompact (L.comapMulLeft t : Set R) := by
  have h : (L.comapMulLeft t : Set R) = Homeomorph.smul t ⁻¹' L := by
    ext x
    simp [Units.smul_def]
  rw [h]
  exact (Homeomorph.smul t).isCompact_preimage.mpr hL

end OpenAddSubgroup
