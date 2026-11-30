/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Connected.Separation

/-!
# Scalar actions on discrete spaces

Any scalar action of a discrete space on a discrete space is jointly continuous. This supplies
the continuity hypothesis for discrete coefficient modules without requiring algebraic laws
on the scalar action.

A continuous action on a discrete space also restricts along an injective equivariant map: an
injective map out of a discrete space into a discrete space is inducing. This gives the
continuity of an action on a ring with the discrete topology from its continuity on a discrete
field containing it, such as a fraction field.

A space acting faithfully with locally constant orbit maps is totally separated
(`TauCeti.totallySeparatedSpace_of_isLocallyConstant_smul`). Maps into a compact space acting
faithfully with locally constant orbit maps are continuous when they intertwine along an injection
with an action whose orbit maps at points in the image are locally constant
(`TauCeti.continuous_of_isLocallyConstant_smul`), and maps between compact spaces acting faithfully
with locally constant orbit maps that intertwine the actions are closed embeddings
(`TauCeti.isClosedEmbedding_of_smul_eq_smul`).

## Main results

* `TauCeti.continuousSMul_of_discreteTopology`: scalar actions between discrete spaces are
  continuous.
* `Function.Injective.continuousSMul_of_discreteTopology`: a continuous action on a discrete
  space is continuous on a discrete space mapping injectively and equivariantly into it, and
  `Function.Injective.elim_continuousSMul_discreteTopology` applies results about such discrete
  spaces without putting a topology on the source.
* `TauCeti.totallySeparatedSpace_of_isLocallyConstant_smul`,
  `TauCeti.continuous_of_isLocallyConstant_smul`,
  `TauCeti.isClosedEmbedding_of_smul_eq_smul`: separation, continuity, and closed-embedding
  criteria from locally constant orbit maps.

## Provenance

The locally constant orbit-map section (`TauCeti.totallySeparatedSpace_of_isLocallyConstant_smul`,
`TauCeti.continuous_of_isLocallyConstant_smul`, and `TauCeti.isClosedEmbedding_of_smul_eq_smul`) is
adapted from the formalization by Levent Alpöge (with Luke Sernau) in `lsernau/grh-lean` at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/ClassField/Places/ProfiniteGalois.lean`, together with path, module, and import
updates from `leanprover-community/riemann-hypothesis` (`47fcde57c49eedd5a6352f4c8745d30bebbe4b0b`,
`dba5aded4bf78456fb1df3d46e7c73a1c0d009d6`, `481bcab76c4f9e841bf6d88b2a21ab93098e69ee`,
`5164fa12d2df4dc68508d4ab7238aa5f66c94370`, and `b729dcfe9f0cd78aebcc448c214d1d634e7152f6`).
-/

public section

namespace TauCeti

/-- A scalar action between discrete spaces is jointly continuous, since the product of the
scalar space and the acted-on space is discrete. -/
instance (priority := 100) continuousSMul_of_discreteTopology {R M : Type*} [TopologicalSpace R]
    [TopologicalSpace M] [DiscreteTopology R] [DiscreteTopology M] [SMul R M] :
    ContinuousSMul R M :=
  ⟨continuous_of_discreteTopology⟩

end TauCeti

section Injective

variable {G B L : Type*} [SMul G B] [SMul G L] [TopologicalSpace G] [TopologicalSpace L]
  [DiscreteTopology L] [ContinuousSMul G L] {f : B → L}

open Topology in
/-- If `G` acts continuously on a space `L` with the discrete topology, and `f : B → L` is
injective and equivariant, then the action of `G` on `B` is continuous for the discrete topology
on `B`. -/
theorem Function.Injective.continuousSMul_of_discreteTopology [TopologicalSpace B]
    [DiscreteTopology B] (hf : Function.Injective f)
    (hsmul : ∀ (g : G) (b : B), f (g • b) = g • f b) : ContinuousSMul G B :=
  IsInducing.continuousSMul (f := id)
    (isInducing_iff_nhds.mpr fun b ↦ by
      simp [nhds_discrete, Filter.comap_pure, ← Set.image_singleton, hf.preimage_image])
    continuous_id (hsmul _ _)

/-- A statement proved for a continuous action of `G` on `B` with the discrete topology holds as
soon as `B` maps injectively and equivariantly into a space `L` with the discrete topology on which
the action is continuous. This applies results stated for discrete rings, such as Mathlib's
`Algebra.IsInvariant.isIntegral_of_profinite`, to a ring through its fraction field, without
putting a topology on the ring. -/
theorem Function.Injective.elim_continuousSMul_discreteTopology (hf : Function.Injective f)
    (hsmul : ∀ (g : G) (b : B), f (g • b) = g • f b) {p : Prop}
    (h : ∀ [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B], p) : p := by
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have := hf.continuousSMul_of_discreteTopology hsmul
  exact h

end Injective

namespace TauCeti

section LocallyConstant

/-- A topological space acting faithfully with locally constant orbit maps is totally
separated. -/
theorem totallySeparatedSpace_of_isLocallyConstant_smul {G X : Type*}
    [TopologicalSpace G] [SMul G X] [FaithfulSMul G X]
    (hG : ∀ x : X, IsLocallyConstant fun g : G ↦ g • x) :
    TotallySeparatedSpace G := by
  refine totallySeparatedSpace_iff_exists_isClopen.mpr fun g₁ g₂ hne ↦ ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.mp ((smul_left_injective' (M := G) (α := X)).ne hne)
  exact ⟨(fun g : G ↦ g • x) ⁻¹' {g₁ • x}, (hG x).isClopen_fiber (g₁ • x), rfl, hx.symm⟩

/-- A map into a compact space acting faithfully with locally constant orbit maps is continuous
if it intertwines along an injection `j` with an action whose orbit maps at points in the image of
`j` are locally constant. -/
theorem continuous_of_isLocallyConstant_smul {G G' X Y : Type*}
    [TopologicalSpace G] [CompactSpace G] [SMul G X] [FaithfulSMul G X]
    (hG : ∀ x : X, IsLocallyConstant fun g : G ↦ g • x)
    [TopologicalSpace G'] [SMul G' Y] {j : X → Y} (hj : Function.Injective j)
    {φ : G' → G} (hφ : ∀ (g : G') (x : X), j (φ g • x) = g • j x)
    (hG' : ∀ x : X, IsLocallyConstant fun g : G' ↦ g • j x) :
    Continuous φ := by
  -- Equip `X` with the discrete topology so `G` embeds as a closed subset of `X → X`.
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have h_emb : Topology.IsClosedEmbedding fun (g : G) (x : X) ↦ g • x :=
    (continuous_pi fun x ↦ (hG x).continuous).isClosedEmbedding smul_left_injective'
  refine h_emb.continuous_iff.mpr (continuous_pi fun x ↦ IsLocallyConstant.continuous ?_)
  have h_const : IsLocallyConstant fun g : G' ↦ j (φ g • x) := by
    simpa only [hφ] using hG' x
  exact h_const.desc _ j hj

/-- A map between compact spaces acting faithfully with locally constant orbit maps on both sides
that intertwines the actions is a closed embedding. -/
theorem isClosedEmbedding_of_smul_eq_smul {G G' X : Type*}
    [TopologicalSpace G] [CompactSpace G] [SMul G X] [FaithfulSMul G X]
    (hG : ∀ x : X, IsLocallyConstant fun g : G ↦ g • x)
    [TopologicalSpace G'] [CompactSpace G'] [SMul G' X] [FaithfulSMul G' X]
    (hG' : ∀ x : X, IsLocallyConstant fun g : G' ↦ g • x)
    (φ : G' → G) (hφ : ∀ (g : G') (x : X), φ g • x = g • x) :
    Topology.IsClosedEmbedding φ := by
  have := totallySeparatedSpace_of_isLocallyConstant_smul hG
  have h_inj : Function.Injective φ := fun g g' h_eq ↦
    eq_of_smul_eq_smul fun x ↦ by rw [← hφ, h_eq, hφ]
  exact (continuous_of_isLocallyConstant_smul hG Function.injective_id hφ hG').isClosedEmbedding
    h_inj

end LocallyConstant

end TauCeti
