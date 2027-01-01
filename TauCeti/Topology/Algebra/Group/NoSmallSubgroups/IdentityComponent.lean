/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups

import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.NoSmallSubgroups.Separation

/-!
# Homomorphisms trivial on the identity component

Let `G` be a topological group whose quotient by its identity component `G⁰` is compact, and hence
profinite. This holds for the idele class group of a number field. A continuous homomorphism from
`G` to a group with no small subgroups, such as `GLₙ(ℂ)`, is trivial on `G⁰` exactly when its kernel
is open, and exactly when its image is finite.

## Main results

* `ContinuousMonoidHom.isOpen_ker_iff_connectedComponentOfOne_le_ker`: the kernel is open exactly
  when it contains the identity component.
* `ContinuousMonoidHom.finite_range_iff_connectedComponentOfOne_le_ker`: the image is finite exactly
  when the kernel contains the identity component.
-/

public section

namespace ContinuousMonoidHom

variable {G G' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace (G ⧸ Subgroup.connectedComponentOfOne G)] [Group G'] [TopologicalSpace G']

/-- If the quotient of `G` by its identity component is compact, then a continuous homomorphism from
`G` to a group with no small subgroups has open kernel exactly when it is trivial on the identity
component. -/
theorem isOpen_ker_iff_connectedComponentOfOne_le_ker (f : G →ₜ* G')
    (hG' : TauCeti.HasNoSmallSubgroups G') :
    IsOpen (f.ker : Set G) ↔ Subgroup.connectedComponentOfOne G ≤ f.ker := by
  refine ⟨Subgroup.connectedComponentOfOne_le_of_isOpen, fun h ↦ ?_⟩
  have hker : (quotientLift f _ h).ker.comap (QuotientGroup.mk' _) = f.ker := by
    ext x
    simp [MonoidHom.mem_ker]
  rw [← hker, Subgroup.coe_comap]
  exact ((quotientLift f _ h).isOpen_ker_of_hasNoSmallSubgroups hG').preimage
    QuotientGroup.continuous_mk

/-- If the quotient of `G` by its identity component is compact, then a continuous homomorphism from
`G` to a group with no small subgroups has finite image exactly when it is trivial on the identity
component. -/
theorem finite_range_iff_connectedComponentOfOne_le_ker (f : G →ₜ* G')
    (hG' : TauCeti.HasNoSmallSubgroups G') :
    (Set.range f).Finite ↔ Subgroup.connectedComponentOfOne G ≤ f.ker := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : Finite (f : G →* G').range := h.to_subtype
    exact Subgroup.connectedComponentOfOne_le_of_isOpen
      (f.ker.isOpen_of_isClosed_of_finiteIndex (f.isClosed_ker_of_hasNoSmallSubgroups hG'))
  · refine ((quotientLift f _ h).toMonoidHom.finite_range_of_isOpen_ker
      ((quotientLift f _ h).isOpen_ker_of_hasNoSmallSubgroups hG')).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨x, quotientLift_mk f _ h x⟩

end ContinuousMonoidHom
