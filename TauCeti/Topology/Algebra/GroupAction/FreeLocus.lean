/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# The free locus of a properly discontinuous group action

For a group acting on a space, the free locus consists of the points with trivial stabilizer.
It is naturally an invariant subspace. If the action is properly discontinuous on a locally
compact Hausdorff space, this subspace is open: a sufficiently small neighbourhood of a free
point meets none of its nontrivial translates.

On the free locus, the orbit projection is a quotient covering map. In particular it is both a
covering map and a local homeomorphism. This separates the unramified part of a quotient from
points with nontrivial stabilizer, where the full orbit projection need not be a covering map.
The free locus is locally compact and the action on it is free and properly discontinuous, so
the generic constructions for free properly discontinuous quotients apply to it by instance
search.

The complement of the free locus is the union of the sets of fixed points of the elements `g ≠ 1`
(`TauCeti.compl_freeLocus_eq_iUnion_fixedBy`), and this union is locally finite
(`TauCeti.locallyFinite_fixedBy`). So the free locus is dense if the group is countable, the space
is a Hausdorff Baire space and these sets have empty interior
(`TauCeti.dense_freeLocus_of_interior_fixedBy_eq_empty`).

If these sets of fixed points have empty interior, then the orbit projection is locally injective
only if the action is free (`TauCeti.isCancelSMul_of_isLocallyInjective_quotientMk`). In
particular this holds if it is a local homeomorphism. For a properly discontinuous action on a
locally compact Hausdorff space, the orbit projection is then a covering map if and only if the
action is free (`TauCeti.isCoveringMap_quotientMk_iff_isCancelSMul`).
-/

public section

namespace TauCeti

open Topology

variable (G : Type*) (X : Type*) [Group G] [MulAction G X]

/-- The invariant subspace of points whose stabilizer is trivial. -/
def freeLocus : SubMulAction G X where
  carrier := {x | MulAction.stabilizer G x = ⊥}
  smul_mem' g x hx := by
    have hx' : MulAction.stabilizer G x = ⊥ := hx
    exact (MulAction.stabilizer_smul_eq_stabilizer_map_conj g x).trans
      (by rw [hx', Subgroup.map_bot])

@[simp]
theorem mem_freeLocus {x : X} : x ∈ freeLocus G X ↔ MulAction.stabilizer G x = ⊥ :=
  Iff.rfl

/-- The points outside the free locus are the fixed points of the elements different from `1`. -/
theorem compl_freeLocus_eq_iUnion_fixedBy :
    (freeLocus G X : Set X)ᶜ = ⋃ g : {g : G // g ≠ 1}, MulAction.fixedBy X (g : G) := by
  ext x
  rw [Set.mem_compl_iff, SetLike.mem_coe, mem_freeLocus, Subgroup.eq_bot_iff_forall]
  simp only [MulAction.mem_stabilizer_iff, Set.mem_iUnion, MulAction.mem_fixedBy, Subtype.exists]
  push Not
  exact exists_congr fun g ↦ ⟨fun ⟨h, h1⟩ ↦ ⟨h1, h⟩, fun ⟨h1, h⟩ ↦ ⟨h, h1⟩⟩

/-- An injective equivariant map carries the free locus onto the part of the free locus in its
range. -/
theorem image_freeLocus_of_injective {Y : Type*} [MulAction G Y] {f : X → Y}
    (hf : Function.Injective f) (hfG : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    f '' freeLocus G X = Set.range f ∩ freeLocus G Y := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Set.mem_range_self x,
      (MulAction.stabilizer_eq_of_injective f hf (hfG · x)).trans hx⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, (MulAction.stabilizer_eq_of_injective f hf (hfG · x)).symm.trans hx, rfl⟩

/-- A nonidentity element of a group moves every point in the free locus. -/
theorem smul_ne_of_ne_one {x : X} (hx : x ∈ freeLocus G X) {g : G} (hg : g ≠ 1) :
    g • x ≠ x := fun h ↦
  hg (Subgroup.mem_bot.1
    ((mem_freeLocus G X).1 hx ▸ MulAction.mem_stabilizer_iff.2 h))

/-- Representatives of the same orbit have equivalent free-locus membership. -/
theorem mem_freeLocus_iff_of_quotientMk_eq {x y : X}
    (h : (Quotient.mk (MulAction.orbitRel G X) x : MulAction.orbitRel.Quotient G X) =
      Quotient.mk (MulAction.orbitRel G X) y) :
    x ∈ freeLocus G X ↔ y ∈ freeLocus G X := by
  have hrel : MulAction.orbitRel G X x y := Quotient.exact h
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel
  obtain ⟨g, hg⟩ := hrel
  rw [← hg]
  exact (freeLocus G X).smul_mem_iff' g

/-- The action restricted to the free locus is free. -/
instance freeLocus.instIsCancelSMul : IsCancelSMul G (freeLocus G X) := by
  rw [isCancelSMul_iff_stabilizer_eq_bot]
  intro x
  rw [SubMulAction.stabilizer_of_subMul, x.property]

/-- The action on the free locus is continuous in the point when the ambient action is. -/
instance freeLocus.instContinuousConstSMul [TopologicalSpace X] [ContinuousConstSMul G X] :
    ContinuousConstSMul G (freeLocus G X) :=
  Topology.IsInducing.subtypeVal.continuousConstSMul id rfl

/-- The orbit space of the free locus of a continuous action on a second countable space is
second countable. -/
instance freeLocus.instSecondCountableTopologyQuotient [TopologicalSpace X]
    [SecondCountableTopology X] [ContinuousConstSMul G X] :
    SecondCountableTopology (MulAction.orbitRel.Quotient G (freeLocus G X)) :=
  have : SecondCountableTopology (freeLocus G X) :=
    inferInstanceAs (SecondCountableTopology (freeLocus G X : Set X))
  ContinuousConstSMul.secondCountableTopology

/-- **Density of the free locus**: if a countable group acts by continuous maps on a Hausdorff Baire
space and the fixed points of every element `g ≠ 1` have empty interior, then the points with
trivial stabilizer are dense. -/
theorem dense_freeLocus_of_interior_fixedBy_eq_empty [Countable G] [TopologicalSpace X] [T2Space X]
    [BaireSpace X] [ContinuousConstSMul G X]
    (h : ∀ g : G, g ≠ 1 → interior (MulAction.fixedBy X g) = ∅) :
    Dense (freeLocus G X : Set X) := by
  rw [← compl_compl (freeLocus G X : Set X), compl_freeLocus_eq_iUnion_fixedBy, Set.compl_iUnion]
  exact dense_iInter_of_isOpen (fun g ↦ (isClosed_fixedBy (g : G)).isOpen_compl)
    fun g ↦ interior_eq_empty_iff_dense_compl.1 (h g g.property)

/-- The sets of fixed points of the elements of a group acting properly discontinuously on a weakly
locally compact space form a locally finite family. -/
theorem locallyFinite_fixedBy [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    [ProperlyDiscontinuousSMul G X] : LocallyFinite fun g : G ↦ MulAction.fixedBy X g := fun x ↦
  let ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  ⟨K, hKx, (properlyDiscontinuousSMul_iff.1 ‹_› hK hK).subset
    fun _ ⟨y, hgy, hy⟩ ↦ ⟨y, ⟨y, hy, hgy⟩, hy⟩⟩

section Topology

section IsLocallyInjective

variable {G X} [TopologicalSpace X] [ContinuousConstSMul G X]

/-- If the orbit projection is injective near a fixed point `x` of `g`, then `g` fixes every point
near `x`. -/
theorem mem_interior_fixedBy_of_injOn_quotientMk {x : X} {U : Set X} (hU : U ∈ 𝓝 x)
    (hinj : Set.InjOn (Quotient.mk (MulAction.orbitRel G X)) U) {g : G} (hg : g • x = x) :
    x ∈ interior (MulAction.fixedBy X g) := by
  have hgU : (g • ·) ⁻¹' U ∈ 𝓝 x :=
    (continuous_const_smul g).continuousAt.preimage_mem_nhds (by rwa [hg])
  refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Filter.inter_mem hU hgU) ?_)
  exact fun y hy ↦ hinj hy.2 hy.1 (Quotient.sound (MulAction.mem_orbit y g))

/-- **The orbit projection is ramified along nontrivial stabilizers**: if the sets of fixed points
of the elements `g ≠ 1` have empty interior and the orbit projection is locally injective, then the
action is free. -/
theorem isCancelSMul_of_isLocallyInjective_quotientMk
    (h : ∀ g : G, g ≠ 1 → interior (MulAction.fixedBy X g) = ∅)
    (hq : IsLocallyInjective (Quotient.mk (MulAction.orbitRel G X))) : IsCancelSMul G X := by
  refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun g x hg ↦ by_contra fun hg1 ↦ ?_
  obtain ⟨U, hU, hx, hinj⟩ := hq x
  have hmem := mem_interior_fixedBy_of_injOn_quotientMk (hU.mem_nhds hx) hinj hg
  rwa [h g hg1] at hmem

end IsLocallyInjective

variable [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X]

variable {G X} in
/-- **The orbit projection is a covering map exactly when the action is free**, for a properly
discontinuous action on a locally compact Hausdorff space for which the sets of fixed points of the
elements `g ≠ 1` have empty interior. -/
theorem isCoveringMap_quotientMk_iff_isCancelSMul
    (h : ∀ g : G, g ≠ 1 → interior (MulAction.fixedBy X g) = ∅) :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel G X)) ↔ IsCancelSMul G X :=
  ⟨fun hq ↦ isCancelSMul_of_isLocallyInjective_quotientMk h hq.isLocalHomeomorph.isLocallyInjective,
    fun _ ↦ (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G)).isCoveringMap⟩

/-- The free locus of a properly discontinuous action on a locally compact Hausdorff space is
open. -/
theorem isOpen_freeLocus : IsOpen (freeLocus G X : Set X) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU, hdisjoint⟩ :=
    ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G x
  filter_upwards [hU] with y hy
  refine (mem_freeLocus G X).mpr (Subgroup.eq_bot_iff_forall _ |>.mpr fun g hg ↦ ?_)
  rw [MulAction.mem_stabilizer_iff] at hg
  rw [← Subgroup.mem_bot, ← (mem_freeLocus (G := G) (X := X)).mp hx,
    MulAction.mem_stabilizer_iff]
  exact hdisjoint g ⟨y, ⟨y, hy, hg⟩, hy⟩

/-- The free locus of a properly discontinuous action on a locally compact Hausdorff space is
locally compact, being open. -/
instance freeLocus.instLocallyCompactSpace : LocallyCompactSpace (freeLocus G X) :=
  (isOpen_freeLocus G X).locallyCompactSpace

/-- On the free locus of a properly discontinuous action, the ordinary orbit projection is a
quotient covering map. -/
theorem isQuotientCoveringMap_quotientMk_freeLocus :
    IsQuotientCoveringMap
      (Quotient.mk (MulAction.orbitRel G (freeLocus G X))) G :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The orbit projection from the free locus of a properly discontinuous action is a covering
map. -/
theorem isCoveringMap_quotientMk_freeLocus :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel G (freeLocus G X))) :=
  (isQuotientCoveringMap_quotientMk_freeLocus G X).isCoveringMap

/-- The orbit projection from the free locus of a properly discontinuous action is a local
homeomorphism. -/
theorem isLocalHomeomorph_quotientMk_freeLocus :
    IsLocalHomeomorph (Quotient.mk (MulAction.orbitRel G (freeLocus G X))) :=
  (isCoveringMap_quotientMk_freeLocus G X).isLocalHomeomorph

end Topology

end TauCeti
