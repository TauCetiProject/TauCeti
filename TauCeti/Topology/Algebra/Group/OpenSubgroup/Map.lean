/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Images of open subgroups under open homomorphisms

Mathlib pulls open subgroups back along continuous homomorphisms (`OpenSubgroup.comap`). This file
pushes them forward along open homomorphisms, and shows that the images of the open normal subgroups
of a compact group are cofinal among the open subgroups of the target.

## Main definitions

* `OpenSubgroup.map f hf U`: the image of the open subgroup `U` under the open homomorphism `f`.

## Main results

* `OpenSubgroup.map_mono`: taking images preserves inclusions.
* `OpenSubgroup.map_le_iff_le_comap`: images are left adjoint to preimages.
* `OpenSubgroup.exists_openNormalSubgroup_map_le`: an open subgroup whose preimage has finite index,
  for instance because the source is compact, contains the image of an open normal subgroup.
-/

public section

namespace OpenSubgroup

variable {G N : Type*} [Group G] [TopologicalSpace G] [Group N] [TopologicalSpace N]
  (f : G →* N) (hf : IsOpenMap f)

/-- The image of an open subgroup under an open homomorphism, as an open subgroup. -/
@[to_additive /-- The image of an open additive subgroup under an open homomorphism, as an open
additive subgroup. -/]
def map (U : OpenSubgroup G) : OpenSubgroup N :=
  ⟨U.toSubgroup.map f, hf _ U.isOpen⟩

@[to_additive (attr := simp)]
theorem toSubgroup_map (U : OpenSubgroup G) : (U.map f hf).toSubgroup = U.toSubgroup.map f :=
  (rfl)

@[to_additive (attr := simp, norm_cast)]
theorem coe_map (U : OpenSubgroup G) : (U.map f hf : Set N) = f '' U :=
  (rfl)

@[to_additive (attr := simp)]
theorem mem_map {U : OpenSubgroup G} {x : N} : x ∈ U.map f hf ↔ ∃ g ∈ U, f g = x :=
  Iff.rfl

/-- Taking images of open subgroups preserves inclusions. -/
@[to_additive /-- Taking images of open additive subgroups preserves inclusions. -/]
theorem map_mono {U V : OpenSubgroup G} (h : U ≤ V) : U.map f hf ≤ V.map f hf :=
  Subgroup.map_mono (f := f) h

variable {f}

/-- The image of `U` lies in `V` exactly when `U` lies in the preimage of `V`. -/
@[to_additive /-- The image of `U` lies in `V` exactly when `U` lies in the preimage of `V`. -/]
theorem map_le_iff_le_comap (hc : Continuous f) {U : OpenSubgroup G} {V : OpenSubgroup N} :
    U.map f hf ≤ V ↔ U ≤ V.comap f hc :=
  Subgroup.map_le_iff_le_comap (f := f) (K := U.toSubgroup) (H := V.toSubgroup)

/-- **Images of open normal subgroups are cofinal**: an open subgroup whose preimage under a
continuous open homomorphism has finite index contains the image of an open normal subgroup. If the
source is compact, every open subgroup of the target has this property. -/
@[to_additive /-- **Images of open normal additive subgroups are cofinal**: an open additive
subgroup whose preimage under a continuous open homomorphism has finite index contains the image of
an open normal additive subgroup. If the source is compact, every open additive subgroup of the
target has this property. -/]
theorem exists_openNormalSubgroup_map_le [SeparatelyContinuousMul G] (hc : Continuous f)
    (V : OpenSubgroup N) [(V.comap f hc).toSubgroup.FiniteIndex] :
    ∃ U : OpenNormalSubgroup G, U.toOpenSubgroup.map f hf ≤ V := by
  obtain ⟨U, hU, -⟩ := (V.comap f hc).exists_openNormalSubgroup_le
  exact ⟨U, (map_le_iff_le_comap hf hc).2 hU⟩

end OpenSubgroup
