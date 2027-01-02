/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Bundle.SubgroupFamily
public import TauCeti.Topology.Algebra.Group.Profinite.ProC

/-!
# Bundles of pro-`C` groups

For a class `C` of finite groups, a bundle of groups is a **bundle of pro-`C` groups** when each of
its fibres is a pro-`C` group (Neukirch–Schmidt–Wingberg, Definition (4.3.1)). Over a profinite
base with profinite total space these are the bundles indexing free pro-`C` products over a
profinite space.

The bundle of a family `(H x)` of subgroups of a topological group `G` is a bundle of pro-`C`
groups exactly when each `H x` is pro-`C`, and this holds whenever `G` is a profinite pro-`C`
group.

## Main definitions

* `TauCeti.GroupBundle.IsProC`: every fibre is pro-`C`.

## Main results

* `TauCeti.GroupBundle.isProC_ofSubgroups_iff`: the bundle of a family of subgroups is a bundle
  of pro-`C` groups exactly when each member of the family is pro-`C`.
* `TauCeti.GroupBundle.isProC_ofSubgroups`: every family of subgroups of a profinite pro-`C`
  group gives a bundle of pro-`C` groups.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
  Definition (4.3.1) and Lemma (4.3.3).
-/

public section

namespace TauCeti

namespace GroupBundle

universe u v w x

variable (C : FiniteGroupClass.{w}) {X : Type u} {E : Type v} [TopologicalSpace X]
  [TopologicalSpace E]

/-- A bundle of groups is a **bundle of pro-`C` groups** when each of its fibres is a pro-`C`
group (Neukirch–Schmidt–Wingberg, Definition (4.3.1)). -/
protected def IsProC (B : GroupBundle X E) : Prop :=
  ∀ x, TauCeti.IsProC C (B.Fiber x)

theorem isProC_iff {B : GroupBundle X E} : B.IsProC C ↔ ∀ x, TauCeti.IsProC C (B.Fiber x) :=
  Iff.rfl

variable {G : Type x} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : X → Subgroup G)

/-- The bundle of a family of subgroups is a bundle of pro-`C` groups exactly when each member of
the family is pro-`C`. -/
theorem isProC_ofSubgroups_iff : (ofSubgroups H).IsProC C ↔ ∀ x, TauCeti.IsProC C (H x) :=
  forall_congr' fun x ↦ isProC_congr (ofSubgroupsFiberEquiv H x)

/-- **The bundle of a family of subgroups of a profinite pro-`C` group is a bundle of pro-`C`
groups.** Combined with `TauCeti.IsContinuousSubgroupFamily.compactSpace`, a continuous family of
subgroups of a profinite pro-`C` group over a profinite base gives a bundle of pro-`C` groups with
profinite total space. -/
theorem isProC_ofSubgroups [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : TauCeti.IsProC C G) : (ofSubgroups H).IsProC C :=
  (isProC_ofSubgroups_iff C H).mpr fun x ↦ hG.subgroup (H x)

end GroupBundle

end TauCeti
