/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.GroupTheory.GroupAction.Orbit.Card

/-!
# Scalar actions on discrete spaces, and stabilizers of sets

Any scalar action of a discrete space on a discrete space is jointly continuous. This supplies
the continuity hypothesis for discrete coefficient modules without requiring algebraic laws
on the scalar action. Every action on the one-point space is continuous
(`PUnit.continuousSMul`), so a point is a `G`-space for every topological monoid `G`.

A continuous action on a discrete space also restricts along an injective equivariant map: an
injective map out of a discrete space into a discrete space is inducing. This gives the
continuity of an action on a ring with the discrete topology from its continuity on a discrete
field containing it, such as a fraction field.

Compact open sets take the place of points when the space is not discrete. If `C` is a compact open
subset of a space with a continuous action of `G`, then `g • C ⊆ C` is an open condition on `g`, so
the stabilizer of `C` is open as soon as inversion on `G` is continuous. For compact `G` the
translates of `C` are finite in number, and this needs no compatibility of the topology of `G`
with its group structure.

## Main results

* `TauCeti.continuousSMul_of_discreteTopology`: scalar actions between discrete spaces are
  continuous.
* `PUnit.continuousSMul`: every action on the one-point space is continuous.
* `MulAction.isClosed_stabilizer_set`: stabilizers of clopen sets under a continuous action are
  closed; on a discrete space, all set stabilizers are.
* `IsCompact.isOpen_stabilizer`: stabilizers of compact open sets under a continuous action are
  open.
* `IsCompact.finite_orbit`: a compact open set has finitely many translates under a compact group.
* `MulAction.finite_orbit_of_isOpen_stabilizer`: under a compact group, a point with open
  stabilizer has a finite orbit.
* `Function.Injective.continuousSMul_of_discreteTopology`: a continuous action on a discrete
  space is continuous on a discrete space mapping injectively and equivariantly into it, and
  `Function.Injective.elim_continuousSMul_discreteTopology` applies results about such discrete
  spaces without putting a topology on the source.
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

universe u in
/-- Every action on the one-point space is continuous. -/
instance PUnit.continuousSMul {M : Type*} [TopologicalSpace M] [SMul M PUnit.{u + 1}] :
    ContinuousSMul M PUnit.{u + 1} :=
  ⟨continuous_of_const fun _ _ ↦ Subsingleton.elim _ _⟩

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

section Stabilizer

open scoped Pointwise

/-- **Stabilizers of clopen sets are closed.** If `G` acts continuously on a space `X`, the
stabilizer of any clopen set `s ⊆ X` is closed in `G`; for `X` discrete, every set is clopen
(`isClopen_discrete`). -/
theorem MulAction.isClosed_stabilizer_set {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace G] [TopologicalSpace X] [ContinuousSMul G X] {s : Set X}
    (hs : IsClopen s) : IsClosed (MulAction.stabilizer G s : Set G) := by
  -- The stabilizer is the intersection over `x` of the preimages of `{y | y ∈ s ↔ x ∈ s}` under
  -- the orbit maps; that set is `s` or its complement, so closed.
  have : (MulAction.stabilizer G s : Set G) = ⋂ x : X, (· • x) ⁻¹' {y | y ∈ s ↔ x ∈ s} :=
    Set.ext fun g ↦ by simpa using MulAction.mem_stabilizer_set (a := g) (s := s)
  rw [this]
  refine isClosed_iInter fun x ↦ IsClosed.preimage (by fun_prop) ?_
  by_cases hx : x ∈ s
  · rw [show {y | y ∈ s ↔ x ∈ s} = s from Set.ext fun y ↦ by simp [hx]]
    exact hs.isClosed
  · rw [show {y | y ∈ s ↔ x ∈ s} = sᶜ from Set.ext fun y ↦ by simp [hx]]
    exact hs.isOpen.isClosed_compl

/-- A point with open stabilizer has a finite orbit under a compact group. No topology on the
space acted on is needed. -/
@[to_additive /-- A point with open stabilizer has a finite orbit under a compact additive group.
No topology on the space acted on is needed. -/]
theorem MulAction.finite_orbit_of_isOpen_stabilizer {G X : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [MulAction G X] {x : X}
    (h : IsOpen (MulAction.stabilizer G x : Set G)) : (MulAction.orbit G x).Finite :=
  (MulAction.finite_orbit_iff_finiteIndex_stabilizer x).2
    (Subgroup.finiteIndex_iff_finite_quotient.2 (Subgroup.quotient_finite_of_isOpen _ h))

section CompactOpen

open Set Topology

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {C : Set X}

/-- If a group with continuous inversion acts continuously on a space `X`, the stabilizer
`{g | g • C = C}` of a compact open set `C ⊆ X` is open. -/
@[to_additive IsCompact.isOpen_addStabilizer /-- If an additive group with continuous negation acts
continuously on a space `X`, the stabilizer `{g | g +ᵥ C = C}` of a compact open set `C ⊆ X` is
open. -/]
theorem IsCompact.isOpen_stabilizer [ContinuousInv G] (hC : IsCompact C) (hCo : IsOpen C) :
    IsOpen (MulAction.stabilizer G C : Set G) := by
  have hV : IsOpen {g : G | ∀ x ∈ C, g • x ∈ C} := isOpen_iff_mem_nhds.2 fun g hg ↦
    hC.eventually_forall_of_forall_eventually fun x hx ↦
      continuous_smul.continuousAt.preimage_mem_nhds (hCo.mem_nhds (hg x hx))
  convert hV.inter (hV.preimage continuous_inv) using 1
  ext g
  simp only [SetLike.mem_coe, MulAction.mem_stabilizer_set, mem_inter_iff, mem_preimage,
    mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨fun x hx ↦ (h x).2 hx, fun x hx ↦ (h (g⁻¹ • x)).1 (by simpa using hx)⟩,
    fun h x ↦ ⟨fun hx ↦ by simpa using h.2 _ hx, h.1 x⟩⟩

/-- A compact open set has only finitely many translates under a compact group acting
continuously. The multiplication and the inversion of the group need not be continuous. -/
@[to_additive IsCompact.finite_addOrbit /-- A compact open set has only finitely many translates
under a compact additive group acting continuously. The addition and the negation of the group need
not be continuous. -/]
theorem IsCompact.finite_orbit [CompactSpace G] (hC : IsCompact C) (hCo : IsOpen C) :
    (MulAction.orbit G C).Finite := by
  -- by compactness, every translate lies in one of finitely many translates `g • C`, `g ∈ t`
  have hN (g : G) : {h : G | ∀ x ∈ C, h • x ∈ g • C} ∈ 𝓝 g :=
    hC.eventually_forall_of_forall_eventually fun x hx ↦
      continuous_smul.continuousAt.preimage_mem_nhds
        ((hCo.smul g).mem_nhds (smul_mem_smul_set hx))
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _ hN
  have hcover (h : G) : ∃ g ∈ t, h • C ⊆ g • C := by
    obtain ⟨g, hg, hgh⟩ := mem_iUnion₂.1 (ht.ge (mem_univ h))
    exact ⟨g, hg, smul_set_subset_iff.2 hgh⟩
  obtain ⟨g₁, hg₁, -⟩ := hcover 1
  obtain ⟨g₀, -, hmax⟩ := t.exists_maximalFor (fun g ↦ g • C) ⟨g₁, hg₁⟩
  -- one translate `g₀ • C` is maximal, so all are, and each one equals one of the finitely many
  refine (t.finite_toSet.image (· • C)).subset ?_
  rintro _ ⟨h, rfl⟩
  obtain ⟨g, hg, hgC⟩ := hcover h
  obtain ⟨g', hg', hgC'⟩ := hcover (g₀ * h⁻¹ * g)
  have h₀ : g₀ • C ⊆ (g₀ * h⁻¹ * g) • C := by
    simpa [mul_smul] using smul_set_mono (a := g₀ * h⁻¹) hgC
  have h₁ : (g₀ * h⁻¹ * g) • C ⊆ g₀ • C := hgC'.trans (hmax hg' (h₀.trans hgC'))
  refine ⟨g, hg, Subset.antisymm ?_ hgC⟩
  rwa [mul_smul, mul_smul, smul_set_subset_smul_set_iff, smul_set_subset_iff_subset_inv_smul_set,
    inv_inv] at h₁

end CompactOpen

end Stabilizer
