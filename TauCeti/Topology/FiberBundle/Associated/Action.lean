/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Homotopy

/-!
# Fibrewise actions on associated bundles

Let `P → B` be a principal `G`-bundle and `F` a space with an action of `G`. An action of a second
group `L` on `F` commuting with that of `G` acts on the associated bundle `P ×_G F` over `B`, by
`l • [p, v] = [p, l • v]`. This file shows that the action on the total space is continuous when the
action on `F` is, that maps of associated bundles induced by `L`-equivariant maps are
`L`-equivariant, and that `l` fixes `[p, v]` exactly when it fixes `v`. The main case is an abelian
group `G = L`, for which every associated bundle carries this action of `G`. It covers the identity
of the base, and its fixed locus is the associated bundle of the fixed locus of `F`.

## Main results

* `TauCeti.AssociatedBundle.continuousSMul_totalSpace`: the action on the total space is continuous.
* `TauCeti.AssociatedBundle.totalSpaceMap_smul`: naturality.
* `TauCeti.AssociatedBundle.smul_totalSpaceMk_mk_eq_iff`: the fixed points.

## References

* T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, §I.8.
-/

public section

open Bundle Topology

namespace TauCeti.AssociatedBundle

variable {G B : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F F' : Type*} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
  [TopologicalSpace F'] [MulAction G F'] [ContinuousSMul G F']
  {L : Type*} [SMul L F] [SMulCommClass G L F] [SMul L F'] [SMulCommClass G L F']

/-- The action of `l` on an associated bundle is the map induced by its action on the fibre. -/
theorem totalSpaceMap_smul_eq_smul (l : L) (z : TotalSpace F (AssociatedBundle G P F)) :
    totalSpaceMap (⟨(l • ·), fun g v ↦ (smul_comm g l v).symm⟩ : F →[G] F) z = l • z := by
  obtain ⟨b, w⟩ := z
  obtain ⟨p, v, rfl⟩ := exists_mk w
  rw [totalSpaceMap_mk, TotalSpace.smul_mk, smul_mk]
  rfl

/-- A continuous action on the fibre, commuting with that of the structure group, acts continuously
on the total space of the associated bundle. -/
instance continuousSMul_totalSpace [TopologicalSpace L] [ContinuousSMul L F] :
    ContinuousSMul L (TotalSpace F (AssociatedBundle G P F)) where
  continuous_smul := by
    simp only [← totalSpaceMap_smul_eq_smul]
    exact continuous_uncurry_totalSpaceMap
      (f := fun l : L ↦ ⟨(l • ·), fun g v ↦ (smul_comm g l v).symm⟩) continuous_smul

/-- The map of associated bundles induced by an equivariant map commutes with a fibrewise action
when the map of the fibres does. -/
theorem totalSpaceMap_smul (f : F →[G] F') {l : L} (hf : ∀ v, f (l • v) = l • f v)
    (z : TotalSpace F (AssociatedBundle G P F)) :
    totalSpaceMap f (l • z) = l • totalSpaceMap f z := by
  obtain ⟨b, w⟩ := z
  obtain ⟨p, v, rfl⟩ := exists_mk w
  simp only [TotalSpace.smul_mk, smul_mk, totalSpaceMap_mk, hf]

/-- An element fixes the class `[p, v]` exactly when it fixes `v`. -/
theorem smul_totalSpaceMk_mk_eq_iff (l : L) {b : B} (p : P b) (v : F) :
    l • (⟨b, mk G p v⟩ : TotalSpace F (AssociatedBundle G P F)) = ⟨b, mk G p v⟩ ↔ l • v = v := by
  rw [TotalSpace.smul_mk, smul_mk, TotalSpace.mk_inj, (mk_bijective p).injective.eq_iff]

end TauCeti.AssociatedBundle
