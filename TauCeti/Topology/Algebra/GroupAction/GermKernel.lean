/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.Topology.Algebra.ConstMulAction

import Mathlib.Topology.GDelta.Basic
import TauCeti.GroupTheory.GroupAction.FixingSubgroup
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.LocallyClosed

/-!
# The germ kernel of a group action

For a group `G` acting on a topological space `X`, the germ kernel at a point `x` is the subgroup
`TauCeti.MulAction.germKernel G x` of the elements acting as the identity on some neighbourhood of
`x`, that is, the elements whose germ at `x` is the germ of the identity. Equivalently, `g` lies in
the germ kernel at `x` exactly when `x` is in the interior of the fixed set of `g`. The germ kernel
lies between the kernel of the action, made of the elements acting trivially on all of `X`, and
the stabilizer of `x`.

For the presentation `[X/G]` of an orbifold by a group action, the germ kernel at `x` is the
ineffective part of the isotropy at `x`: the isotropy elements whose action cannot be seen near
`x`. The effective reduction of the action discards these elements, while the orbifold keeps them.
Transport along the action conjugates germ kernels, as it does stabilizers, so the order of the
germ kernel is a function on the orbit space.

The stabilizer of `x` is the whole isotropy at `x`, and it equals the germ kernel exactly when all
of the isotropy at `x` is ineffective. For a finite group acting continuously on a Hausdorff space,
this happens on a dense open set of points: a point outside it lies on the frontier of the closed
fixed set of some element, and a finite union of such frontiers is closed with empty interior. In
the presentation `[X/G]`, this is the dense open principal part, on which the isotropy reduces to
its ineffective kernel. No smoothness or linearity is needed for this statement.

Intersecting germ kernels over a set `s` gives `TauCeti.MulAction.nhdsFixingSubgroup G s`, the
elements acting as the identity on a neighbourhood of `s`. It refines the pointwise fixing subgroup
`fixingSubgroup G s` and gives, for instance, the diffeomorphisms equal to the identity near the
boundary of a manifold.

## Main declarations

* `TauCeti.MulAction.germKernel G x`: the elements of `G` acting as the identity near `x`.
* `TauCeti.MulAction.mem_germKernel_iff_mem_interior_fixedBy`: `g` is in the germ kernel at `x`
  exactly when `x` is in the interior of the fixed set of `g`.
* `Subgroup.FG.eventually_le_stabilizer_iff_le_germKernel` characterizes when a finitely
  generated subgroup acts as the identity on a common neighbourhood.
* `TauCeti.MulAction.ker_toPermHom_le_germKernel`, `TauCeti.MulAction.germKernel_le_stabilizer`:
  the germ kernel contains the kernel of the action and is contained in the stabilizer.
* `TauCeti.MulAction.germKernel_smul_eq_germKernel_map_conj`: the germ kernel at `h • x` is the
  conjugate by `h` of the germ kernel at `x`.
* `TauCeti.MulAction.nhdsFixingSubgroup G s`: the elements of `G` acting as the identity on a
  neighbourhood of `s`, with `TauCeti.MulAction.mem_nhdsFixingSubgroup_iff`.
* `TauCeti.MulAction.nhdsFixingSubgroup_antitone`, `TauCeti.MulAction.nhdsFixingSubgroup_union`:
  being the identity near a larger set, or near a union, gives a smaller subgroup, or the
  intersection.
* `TauCeti.MulAction.nhdsFixingSubgroup_le_fixingSubgroup`: acting as the identity near `s`
  implies fixing `s` pointwise.
* `TauCeti.MulAction.orbitCardGermKernel G`: the order of the germ kernel as a function on the
  orbit space, well defined by `TauCeti.MulAction.card_germKernel_smul`.
* `TauCeti.MulAction.stabilizer_eq_germKernel_iff_of_stabilizer_le`: at a point whose stabilizer
  lies in a subgroup `H`, the stabilizer is the germ kernel for `G` exactly when it is for `H`.
* `TauCeti.MulAction.setOf_stabilizer_eq_germKernel`: the points whose stabilizer is the germ
  kernel are those lying in no fixed set without lying in its interior.
* `TauCeti.MulAction.isOpen_setOf_stabilizer_eq_germKernel`,
  `TauCeti.MulAction.dense_setOf_stabilizer_eq_germKernel`: for a finite group acting continuously
  on a Hausdorff space, these points form a dense open set.

## References

* A. Adem, J. Leida and Y. Ruan, *Orbifolds and Stringy Topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Ch. 1, for ineffective orbifolds and the
  ineffective kernel of their local group actions.
-/

public section

open Filter MulAction Set Topology

namespace TauCeti.MulAction

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

/-- The germ kernel of the action of `G` at `x`: the subgroup of the elements of `G` that act as
the identity on a neighbourhood of `x`. -/
def germKernel (x : X) : Subgroup G where
  carrier := {g | ∀ᶠ y in 𝓝 x, g • y = y}
  one_mem' := Eventually.of_forall (one_smul G)
  mul_mem' {g h} hg hh := by
    filter_upwards [hg, hh] with y hgy hhy
    rw [mul_smul, hhy, hgy]
  inv_mem' {g} hg := by
    filter_upwards [hg] with y hy
    exact inv_smul_eq_iff.mpr hy.symm

variable {G}

@[simp]
theorem mem_germKernel {x : X} {g : G} : g ∈ germKernel G x ↔ ∀ᶠ y in 𝓝 x, g • y = y :=
  Iff.rfl

/-- An element is in the germ kernel at `x` exactly when `x` is in the interior of its fixed
set. -/
theorem mem_germKernel_iff_mem_interior_fixedBy {x : X} {g : G} :
    g ∈ germKernel G x ↔ x ∈ interior (fixedBy X g) := by
  rw [mem_interior_iff_mem_nhds, ← eventually_mem_set]
  simp only [mem_germKernel, mem_fixedBy]

/-- A finitely generated subgroup fixes some neighbourhood of `x` pointwise if and only if
all its elements belong to the germ kernel at `x`. -/
theorem _root_.Subgroup.FG.eventually_le_stabilizer_iff_le_germKernel {x : X} {H : Subgroup G}
    (hH : H.FG) :
    (∀ᶠ y in 𝓝 x, H ≤ stabilizer G y) ↔ H ≤ germKernel G x := by
  refine ⟨fun h g hg ↦ mem_germKernel.2 (h.mono fun _ hy ↦ mem_stabilizer_iff.1 (hy hg)), ?_⟩
  intro h
  obtain ⟨S, rfl, hS⟩ := (Subgroup.fg_iff H).mp hH
  have hfix : ∀ᶠ y in 𝓝 x, ∀ g ∈ S, g ∈ stabilizer G y :=
    hS.eventually_all.2 fun g hg ↦ (mem_germKernel.1 (h (Subgroup.subset_closure hg))).mono
      fun _ hy ↦ mem_stabilizer_iff.2 hy
  exact hfix.mono fun _ hy ↦ (Subgroup.closure_le _).2 hy

/-- An element of the germ kernel at `x` fixes `x`. -/
theorem germKernel_le_stabilizer (x : X) : germKernel G x ≤ stabilizer G x :=
  fun _ hg ↦ hg.self_of_nhds

/-- An element acting trivially on all of `X` is in the germ kernel at every point. -/
theorem ker_toPermHom_le_germKernel (x : X) : (toPermHom G X).ker ≤ germKernel G x :=
  fun g hg ↦ Eventually.of_forall fun y ↦ by
    simpa using Equiv.Perm.ext_iff.mp (MonoidHom.mem_ker.mp hg) y

/-- The germ kernel at `h • x` is the conjugate by `h` of the germ kernel at `x`. -/
theorem germKernel_smul_eq_germKernel_map_conj [ContinuousConstSMul G X] (h : G) (x : X) :
    germKernel G (h • x) = (germKernel G x).map (MulAut.conj h).toMonoidHom := by
  have hmap : map (h • ·) (𝓝 x) = 𝓝 (h • x) := (Homeomorph.smul h).map_nhds_eq x
  ext g
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_germKernel, mem_germKernel, ← hmap,
    eventually_map]
  refine eventually_congr (Eventually.of_forall fun y ↦ ?_)
  rw [mul_smul, mul_smul, inv_smul_eq_iff]

/-- The germ kernels along an orbit have the same order. -/
theorem card_germKernel_smul [ContinuousConstSMul G X] (h : G) (x : X) :
    Nat.card (germKernel G (h • x)) = Nat.card (germKernel G x) := by
  rw [germKernel_smul_eq_germKernel_map_conj,
    Subgroup.card_map_of_injective (MulAut.conj h).injective]

/-- The stabilizer of `x` normalizes the germ kernel at `x`. -/
theorem stabilizer_le_normalizer_germKernel [ContinuousConstSMul G X] (x : X) :
    stabilizer G x ≤ Subgroup.normalizer (germKernel G x : Set G) := by
  intro h hh
  have hconj := germKernel_smul_eq_germKernel_map_conj h x
  rw [mem_stabilizer_iff.mp hh] at hconj
  refine Subgroup.mem_normalizer_iff.mpr fun g ↦ ?_
  conv_rhs => rw [hconj]
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  simp [mul_assoc]

/-- The germ kernel at `x` is a normal subgroup of the stabilizer of `x`, so the isotropy at `x`
has an effective quotient by its ineffective part. -/
instance normal_germKernel_subgroupOf_stabilizer [ContinuousConstSMul G X] (x : X) :
    ((germKernel G x).subgroupOf (stabilizer G x)).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (germKernel_le_stabilizer x)).mpr
    (stabilizer_le_normalizer_germKernel x)

variable (G) in
/-- The order of the germ kernel as a function on the orbit space: its value at the orbit of `x` is
the order of the germ kernel at `x`, which does not depend on the representative by
`TauCeti.MulAction.card_germKernel_smul`. For the presentation `[X/G]` it is the order of the
ineffective isotropy at a point of the coarse space. -/
noncomputable def orbitCardGermKernel [ContinuousConstSMul G X] : orbitRel.Quotient G X → ℕ :=
  Quotient.lift (fun x ↦ Nat.card (germKernel G x)) fun _ _ ⟨h, hx⟩ ↦
    hx ▸ card_germKernel_smul h _

@[simp]
theorem orbitCardGermKernel_mk [ContinuousConstSMul G X] (x : X) :
    orbitCardGermKernel G (⟦x⟧ : orbitRel.Quotient G X) = Nat.card (germKernel G x) :=
  (rfl)

/-- The germ kernel of the restricted action of a subgroup `H` is the germ kernel of `G` pulled
back to `H`. -/
@[simp]
theorem germKernel_subgroupOf (H : Subgroup G) (x : X) :
    (germKernel G x).subgroupOf H = germKernel H x := by
  ext g
  simp [Subgroup.mem_subgroupOf, Subgroup.smul_def]

/-- If the stabilizer of `y` lies in a subgroup `H`, then the stabilizer of `y` is its germ kernel
for `G` exactly when it is for `H`. This applies to the points of a slice for `H`. -/
theorem stabilizer_eq_germKernel_iff_of_stabilizer_le {H : Subgroup G} {y : X}
    (hy : stabilizer G y ≤ H) :
    stabilizer H y = germKernel H y ↔ stabilizer G y = germKernel G y := by
  rw [← stabilizer_subgroupOf, ← germKernel_subgroupOf, Subgroup.subgroupOf_inj,
    inf_eq_left.mpr hy, inf_eq_left.mpr ((germKernel_le_stabilizer y).trans hy)]

/-- A point has its germ kernel as its stabilizer exactly when it lies in no fixed set without
lying in its interior: every element fixing the point acts as the identity near it. -/
theorem setOf_stabilizer_eq_germKernel :
    {x : X | stabilizer G x = germKernel G x} =
      (⋃ g : G, fixedBy X g \ interior (fixedBy X g))ᶜ := by
  ext x
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, Set.mem_sdiff, not_exists, not_and, not_not]
  refine ⟨fun h g hg ↦ ?_, fun h ↦ le_antisymm (fun g hg ↦ ?_) (germKernel_le_stabilizer x)⟩
  · rw [← mem_germKernel_iff_mem_interior_fixedBy, ← h]
    exact mem_stabilizer_iff.mpr hg
  · exact mem_germKernel_iff_mem_interior_fixedBy.mpr (h g (mem_stabilizer_iff.mp hg))

/-- The set of points whose stabilizer is the germ kernel is invariant under the action. -/
@[simp]
theorem stabilizer_smul_eq_germKernel_iff [ContinuousConstSMul G X] (g : G) (x : X) :
    stabilizer G (g • x) = germKernel G (g • x) ↔ stabilizer G x = germKernel G x := by
  rw [stabilizer_smul_eq_stabilizer_map_conj, germKernel_smul_eq_germKernel_map_conj]
  exact (Subgroup.map_injective (MulAut.conj g).injective).eq_iff

section NhdsFixingSubgroup

variable (G) in
/-- The subgroup of the elements of `G` acting as the identity on a neighbourhood of `s`: the
intersection over `x ∈ s` of the germ kernels at `x`. -/
def nhdsFixingSubgroup (s : Set X) : Subgroup G :=
  ⨅ x ∈ s, germKernel G x

/-- Membership in `nhdsFixingSubgroup G s` is acting as the identity on a neighbourhood of `s`. -/
@[simp]
theorem mem_nhdsFixingSubgroup_iff {s : Set X} {g : G} :
    g ∈ nhdsFixingSubgroup G s ↔ ∀ᶠ y in 𝓝ˢ s, g • y = y := by
  simp only [nhdsFixingSubgroup, Subgroup.mem_iInf, mem_germKernel, eventually_nhdsSet_iff_forall]

variable (G X) in
/-- Acting as the identity near a larger set gives a smaller subgroup. -/
theorem nhdsFixingSubgroup_antitone : Antitone (nhdsFixingSubgroup G : Set X → Subgroup G) :=
  fun _ _ hst _ hg ↦ mem_nhdsFixingSubgroup_iff.mpr
    ((mem_nhdsFixingSubgroup_iff.mp hg).filter_mono (nhdsSet_mono hst))

variable (G X) in
/-- Every element acts as the identity near the empty set. -/
@[simp]
theorem nhdsFixingSubgroup_empty : nhdsFixingSubgroup G (∅ : Set X) = ⊤ :=
  Subgroup.eq_top_iff' _ |>.mpr fun _ ↦ by
    rw [mem_nhdsFixingSubgroup_iff, nhdsSet_empty]
    exact eventually_bot

/-- Acting as the identity near `s ∪ t` is the same as acting as the identity near `s` and near
`t`. -/
@[simp]
theorem nhdsFixingSubgroup_union (s t : Set X) :
    nhdsFixingSubgroup G (s ∪ t) = nhdsFixingSubgroup G s ⊓ nhdsFixingSubgroup G t :=
  Subgroup.ext fun _ ↦ by
    rw [Subgroup.mem_inf, mem_nhdsFixingSubgroup_iff, mem_nhdsFixingSubgroup_iff,
      mem_nhdsFixingSubgroup_iff, nhdsSet_union, eventually_sup]

/-- An element acting as the identity near `s` fixes `s` pointwise. -/
theorem nhdsFixingSubgroup_le_fixingSubgroup (s : Set X) :
    nhdsFixingSubgroup G s ≤ fixingSubgroup G s :=
  fun _ hg ↦ (mem_fixingSubgroup_iff G).mpr fun x hx ↦
    mem_stabilizer_iff.mp
      (germKernel_le_stabilizer x (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hg x) hx))

variable (G X) in
/-- For a faithful action, only the identity acts as the identity near every point. -/
@[simp]
theorem nhdsFixingSubgroup_univ [FaithfulSMul G X] : nhdsFixingSubgroup G (univ : Set X) = ⊥ :=
  eq_bot_iff.mpr <| (nhdsFixingSubgroup_le_fixingSubgroup univ).trans
    (TauCeti.fixingSubgroup_univ (G := G) (α := X)).le

end NhdsFixingSubgroup

section Hausdorff

variable [T2Space X] [ContinuousConstSMul G X]

/-- For an action by continuous maps on a Hausdorff space, the points whose stabilizer is the germ
kernel are those lying on the frontier of no fixed set. -/
private theorem setOf_stabilizer_eq_germKernel_eq_compl_iUnion_frontier :
    {x : X | stabilizer G x = germKernel G x} = (⋃ g : G, frontier (fixedBy X g))ᶜ := by
  simp only [setOf_stabilizer_eq_germKernel, (isClosed_fixedBy _).frontier_eq]

/-- For a finite group acting continuously on a Hausdorff space, the points whose stabilizer is the
germ kernel form an open set. -/
theorem isOpen_setOf_stabilizer_eq_germKernel [Finite G] :
    IsOpen {x : X | stabilizer G x = germKernel G x} := by
  rw [setOf_stabilizer_eq_germKernel_eq_compl_iUnion_frontier, isOpen_compl_iff]
  exact isClosed_iUnion_of_finite fun _ ↦ isClosed_frontier

/-- **The principal part of a finite action.** For a finite group acting continuously on a
Hausdorff space, the points whose stabilizer is the germ kernel form a dense set: generically, an
element fixing a point acts as the identity near it. The set is also open, by
`TauCeti.MulAction.isOpen_setOf_stabilizer_eq_germKernel`. -/
theorem dense_setOf_stabilizer_eq_germKernel [Finite G] :
    Dense {x : X | stabilizer G x = germKernel G x} := by
  rw [setOf_stabilizer_eq_germKernel_eq_compl_iUnion_frontier]
  refine (isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_iUnion_of_finite fun _ ↦
    isClosed_frontier, IsNowhereDense.iUnion fun g ↦ ?_⟩).2
  exact (isClosed_fixedBy g).isNowhereDense_frontier

end Hausdorff

end TauCeti.MulAction
