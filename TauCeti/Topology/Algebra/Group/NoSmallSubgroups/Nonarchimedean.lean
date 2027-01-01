/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Continuous homomorphisms from nonarchimedean groups into groups with no small subgroups

A continuous homomorphism `f : G →ₜ* G'` into a topological group with no small subgroups kills
every subgroup of `G` close enough to `1`
(`MonoidHom.exists_mem_nhds_one_forall_le_ker_of_hasNoSmallSubgroups`). When `G` is
nonarchimedean, every neighbourhood of `1` contains an open subgroup, so the kernel of `f` is open.
This applies to circle-valued characters, and to characters with values in the units of a normed
ring such as `ℂˣ`, which are therefore smooth. If `G` is also compact, for example profinite, then
the characters have finite order.

This is kept apart from `TauCeti.Topology.Algebra.Group.NoSmallSubgroups`, which is widely
imported, so that importing the latter does not bring in the nonarchimedean API.

## Main results

* `ContinuousMonoidHom.isOpen_ker_of_nonarchimedean`: a continuous homomorphism from a
  nonarchimedean group to a group with no small subgroups has open kernel.
* `ContinuousMonoidHom.isOfFinOrder_of_nonarchimedean`: a continuous homomorphism from a compact
  nonarchimedean group to a commutative group with no small subgroups has finite order.
* `ContinuousMonoidHom.isSmoothCharacter`: a continuous character of a nonarchimedean group with
  values in the units of a normed ring with integer norm homogeneity, such as `ℂˣ`, is smooth.
-/

public section

namespace ContinuousMonoidHom

variable {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]

/-- **Continuous homomorphisms from a nonarchimedean group to a group with no small subgroups have
open kernel**: the kernel contains an open subgroup, one inside a neighbourhood of `1` whose
subgroups are all killed. -/
@[to_additive /-- **Continuous additive homomorphisms from a nonarchimedean additive group to an
additive group with no small additive subgroups have open kernel.** -/]
theorem isOpen_ker_of_nonarchimedean {G' : Type*} [Group G'] [TopologicalSpace G']
    (f : G →ₜ* G') (hG' : TauCeti.HasNoSmallSubgroups G') : IsOpen (f.ker : Set G) := by
  obtain ⟨N, hN, hNker⟩ :=
    f.exists_mem_nhds_one_forall_le_ker_of_hasNoSmallSubgroups f.continuous.continuousAt hG'
  obtain ⟨H, hH⟩ := NonarchimedeanGroup.is_nonarchimedean N hN
  exact Subgroup.isOpen_mono (hNker H.toSubgroup hH) H.isOpen

/-- **Continuous characters of a compact nonarchimedean group have finite order**, if they take
values in a commutative group with no small subgroups, such as the circle or `ℂˣ`. -/
theorem isOfFinOrder_of_nonarchimedean [CompactSpace G] {H : Type*} [CommGroup H]
    [TopologicalSpace H] [ContinuousMul H] (χ : G →ₜ* H) (hH : TauCeti.HasNoSmallSubgroups H) :
    IsOfFinOrder χ :=
  χ.isOfFinOrder_coe.1 (MonoidHom.isOfFinOrder_of_isOpen_ker _ (χ.isOpen_ker_of_nonarchimedean hH))

/-- **Continuous characters of nonarchimedean groups are smooth.** A continuous homomorphism from a
nonarchimedean group to the units of a normed ring with integer norm homogeneity, such as `ℂˣ`, has
open kernel, since these units have no small subgroups. -/
theorem isSmoothCharacter {A : Type*} [NormedRing A] [NormSMulClass ℤ A] (f : G →ₜ* Aˣ) :
    TauCeti.IsSmoothCharacter (f : G →* Aˣ) :=
  TauCeti.isSmoothCharacter_iff.2 <|
    f.isOpen_ker_of_nonarchimedean (TauCeti.hasNoSmallSubgroups_units A)

end ContinuousMonoidHom
