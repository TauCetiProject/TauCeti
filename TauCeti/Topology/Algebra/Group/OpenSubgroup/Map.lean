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
of a compact group under a continuous open homomorphism are cofinal among the open subgroups of the
target.

The proof uses that the preimage of an open subgroup under a continuous homomorphism from a compact
group has finite index and contains an open normal subgroup. Only the multiplication of the target
is assumed to be separately continuous: the range of the homomorphism is a compact group to which
the results of `TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex` apply.

## Main definitions

* `OpenSubgroup.map f hf U`: the image of the open subgroup `U` under the open homomorphism `f`.

## Main results

* `OpenSubgroup.map_mono`: taking images preserves inclusions.
* `OpenSubgroup.map_le_iff_le_comap`: images are left adjoint to preimages.
* `OpenSubgroup.finiteIndex_comap_of_compactSpace`: the preimage of an open subgroup under a
  continuous homomorphism from a compact group has finite index.
* `OpenSubgroup.exists_openNormalSubgroup_le_comap`: such a preimage of finite index contains an
  open normal subgroup.
* `OpenSubgroup.exists_openNormalSubgroup_map_le`: for a continuous open homomorphism, an open
  subgroup whose preimage has finite index, for instance because the source is compact, contains the
  image of an open normal subgroup.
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

/-- **The preimage of an open subgroup under a continuous homomorphism from a compact group has
finite index.** The source need not have separately continuous multiplication. -/
@[to_additive /-- **The preimage of an open additive subgroup under a continuous homomorphism from a
compact additive group has finite index.** The source need not have separately continuous
addition. -/]
instance finiteIndex_comap_of_compactSpace [CompactSpace G] [SeparatelyContinuousMul N]
    (hc : Continuous f) (V : OpenSubgroup N) : (V.comap f hc).toSubgroup.FiniteIndex := by
  have : CompactSpace f.range := isCompact_iff_compactSpace.1 (by simpa using isCompact_range hc)
  have := f.range.toSubmonoid.separatelyContinuousMul
  have hs : Continuous f.range.subtype := continuous_subtypeVal
  have hr : Continuous f.rangeRestrict := hc.subtype_mk _
  simpa only [toSubgroup_comap, Subgroup.comap_comap, MonoidHom.subtype_comp_rangeRestrict] using
    finiteIndex_comap (V.comap f.range.subtype hs) f.rangeRestrict hr

/-- **Open normal subgroups are cofinal among preimages**: if the preimage of an open subgroup under
a continuous homomorphism has finite index, then it contains an open normal subgroup. If the source
is compact, every preimage has this property. -/
@[to_additive /-- **Open normal additive subgroups are cofinal among preimages**: if the preimage of
an open additive subgroup under a continuous homomorphism has finite index, then it contains an open
normal additive subgroup. If the source is compact, every preimage has this property. -/]
theorem exists_openNormalSubgroup_le_comap [SeparatelyContinuousMul N] (hc : Continuous f)
    (V : OpenSubgroup N) [hV : (V.comap f hc).toSubgroup.FiniteIndex] :
    ∃ U : OpenNormalSubgroup G, U.toSubgroup ≤ V.toSubgroup.comap f := by
  have := f.range.toSubmonoid.separatelyContinuousMul
  have hs : Continuous f.range.subtype := continuous_subtypeVal
  have hr : Continuous f.rangeRestrict := hc.subtype_mk _
  have : (V.comap f.range.subtype hs).toSubgroup.FiniteIndex :=
    ⟨by
      rw [← Subgroup.index_comap_of_surjective _ f.rangeRestrict_surjective, toSubgroup_comap,
        Subgroup.comap_comap, MonoidHom.subtype_comp_rangeRestrict, ← toSubgroup_comap V f hc]
      exact hV.index_ne_zero⟩
  obtain ⟨U, hU, -⟩ :=
    (V.comap f.range.subtype hs).exists_openNormalSubgroup_le
  exact ⟨{ toOpenSubgroup := U.toOpenSubgroup.comap f.rangeRestrict hr,
            isNormal' := U.isNormal'.comap _ }, by
    simpa only [toSubgroup_comap, Subgroup.comap_comap, MonoidHom.subtype_comp_rangeRestrict] using
      Subgroup.comap_mono (f := f.rangeRestrict) hU⟩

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
