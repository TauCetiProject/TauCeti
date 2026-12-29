/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Map

/-!
# Actions on the total space of an associated bundle by a commuting group

Let `P → B` be a principal `G`-bundle and let `F` be a space with a continuous action of `G`. An
action of a monoid `K` on `F` which commutes with that of `G` acts on the fibres of the associated
bundle `P ×_G F` (`TauCeti.AssociatedBundle.smul_mk`), hence on its total space
(`Bundle.TotalSpace.instMulAction`), by

`k • [p, v] = [p, k • v]`.

This action is continuous if the action on `F` is
(`TauCeti.AssociatedBundle.continuousSMul_totalSpace`), the point `[p, v]` is fixed by `k` exactly
when `v` is (`TauCeti.AssociatedBundle.smul_totalSpaceMk_mk_eq_self_iff`), and maps of associated
bundles induced by `K`-equivariant maps are `K`-equivariant
(`TauCeti.AssociatedBundle.totalSpaceMap_smul`).

The main example is an abelian group `G` acting on its own Borel construction `EG ×_G F` through
the fibre `F`. The fixed locus of this action is the Borel construction of `F^G`, so theorems on the
fixed locus of an action can be applied to the Borel construction itself.

## References

* T. tom Dieck, *Transformation Groups*, de Gruyter Studies in Mathematics 8, 1987, §I.8.
-/

public section

noncomputable section

open Bundle

namespace TauCeti.AssociatedBundle

variable {G B F : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
  {K : Type*} [Monoid K] [MulAction K F] [SMulCommClass G K F]

/-- The point `[p, v]` is fixed by `k` exactly when `v` is, whatever the frame `p`. -/
theorem smul_totalSpaceMk_mk_eq_self_iff {k : K} {b : B} {p : P b} {v : F} :
    k • (⟨b, mk G p v⟩ : TotalSpace F (AssociatedBundle G P F)) = ⟨b, mk G p v⟩ ↔ k • v = v := by
  rw [TotalSpace.smul_mk, smul_mk, TotalSpace.mk_inj, (mk_bijective p).1.eq_iff]

/-- The action on the total space of an associated bundle is continuous if the action on the model
fibre is. -/
instance continuousSMul_totalSpace [TopologicalSpace K] [ContinuousSMul K F] :
    ContinuousSMul K (TotalSpace F (AssociatedBundle G P F)) where
  continuous_smul := by
    rw [((IsOpenQuotientMap.id (X := K)).prodMap
      (isOpenQuotientMap_totalSpaceMk_mk G P F)).isQuotientMap.continuous_iff]
    refine (Continuous.totalSpaceMk_associatedBundleMk
      (f := fun x : K × (TotalSpace G P × F) ↦ x.2.1.proj) (p := fun x ↦ x.2.1.snd)
      continuous_snd.fst (continuous_fst.smul continuous_snd.snd)).congr fun x ↦ ?_
    exact (congrArg (TotalSpace.mk _) (smul_mk x.2.1.snd x.1 x.2.2)).symm

/-- A map of associated bundles induced by a map which is equivariant for `G` and for `K` is
equivariant for `K`. -/
theorem totalSpaceMap_smul {F' : Type*} [TopologicalSpace F'] [MulAction G F'] [ContinuousSMul G F']
    [MulAction K F'] [SMulCommClass G K F'] (f : F →[G] F') (hf : ∀ (k : K) (v : F),
      f (k • v) = k • f v) (k : K) (z : TotalSpace F (AssociatedBundle G P F)) :
    totalSpaceMap f (k • z) = k • totalSpaceMap f z := by
  obtain ⟨b, w⟩ := z
  obtain ⟨p, v, rfl⟩ := exists_mk w
  rw [TotalSpace.smul_mk, smul_mk, totalSpaceMap_mk, totalSpaceMap_mk, TotalSpace.smul_mk, smul_mk,
    hf]

end TauCeti.AssociatedBundle
