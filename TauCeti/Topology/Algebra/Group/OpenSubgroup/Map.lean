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
pushes them forward along open homomorphisms, functorially, and as a left adjoint to `comap` when
the homomorphism is also continuous. If the preimage of an open subgroup under a continuous open
homomorphism has finite index, which is automatic when the source is compact, then the open subgroup
contains the image of an open normal subgroup. Only the multiplication of the target is assumed to
be separately continuous.

## Main definitions

* `OpenSubgroup.map f hf U`: the image of the open subgroup `U` under the open homomorphism `f`.

## Main results

* `OpenSubgroup.map_id`, `OpenSubgroup.map_map`: images along the identity and along a composite.
* `OpenSubgroup.map_mono`: taking images preserves inclusions.
* `OpenSubgroup.map_le_iff_le_comap`: images are left adjoint to preimages.
* `OpenSubgroup.exists_openNormalSubgroup_map_le`: for a continuous open homomorphism, an open
  subgroup whose preimage has finite index, for instance because the source is compact, contains the
  image of an open normal subgroup.
* `Subgroup.isOpen_map_subtype`: an open subgroup of an open subgroup `J` of `G` is open in `G`.
-/

public section

/-- If `J` is an open subgroup of `G` and `H` is an open subgroup of `J`, then `H` is open in
`G`. -/
@[to_additive /-- If `J` is an open additive subgroup of `G` and `H` is an open additive subgroup of
`J`, then `H` is open in `G`. -/]
theorem Subgroup.isOpen_map_subtype {G : Type*} [Group G] [TopologicalSpace G] {J : Subgroup G}
    (hJ : IsOpen (J : Set G)) {H : Subgroup J} (hH : IsOpen (H : Set J)) :
    IsOpen (H.map J.subtype : Set G) := by
  rw [coe_map]
  exact hJ.isOpenMap_subtypeVal _ hH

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

/-- The image of an open subgroup under the identity is the subgroup itself. -/
@[to_additive (attr := simp) /-- The image of an open additive subgroup under the identity is the
subgroup itself. -/]
theorem map_id (U : OpenSubgroup G) : U.map (.id G) IsOpenMap.id = U :=
  toSubgroup_injective U.toSubgroup.map_id

/-- Taking images along two open homomorphisms in turn is taking the image along their composite. -/
@[to_additive (attr := simp) /-- Taking images along two open homomorphisms in turn is taking the
image along their composite. -/]
theorem map_map {P : Type*} [Group P] [TopologicalSpace P] (g : N →* P) (hg : IsOpenMap g)
    (U : OpenSubgroup G) : (U.map f hf).map g hg = U.map (g.comp f) (hg.comp hf) :=
  toSubgroup_injective (U.toSubgroup.map_map g f)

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
theorem exists_openNormalSubgroup_map_le [SeparatelyContinuousMul N] (hc : Continuous f)
    (V : OpenSubgroup N) [(V.comap f hc).toSubgroup.FiniteIndex] :
    ∃ U : OpenNormalSubgroup G, U.toOpenSubgroup.map f hf ≤ V := by
  obtain ⟨U, hU⟩ := V.exists_openNormalSubgroup_le_comap hc
  exact ⟨U, (map_le_iff_le_comap hf hc).2 hU⟩

end OpenSubgroup
