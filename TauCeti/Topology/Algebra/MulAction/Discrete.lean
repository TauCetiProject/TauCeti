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
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.MulAction.CompactOpen

/-!
# Scalar actions on discrete spaces, and stabilizers of sets

Any scalar action of a discrete space on a discrete space is jointly continuous. This supplies
the continuity hypothesis for discrete coefficient modules without requiring algebraic laws
on the scalar action. Every action on the one-point space is continuous
(`PUnit.continuousSMul`), so a point is a `G`-space for every topological monoid `G`. For discrete
scalars, joint continuity follows from continuity of each scalar map. This applies in
particular to the signs `ℤˣ = {1, -1}`.

A continuous action on a discrete space also restricts along an injective equivariant map: an
injective map out of a discrete space into a discrete space is inducing. This gives the
continuity of an action on a ring with the discrete topology from its continuity on a discrete
field containing it, such as a fraction field.

For a compact open set, local constancy of inverse translates gives an open stabilizer when
inversion is continuous. For compact groups the inverse translates form a finite set even
without continuity of the group operations.

## Main results

* `TauCeti.continuousSMul_of_discreteTopology`: scalar actions between discrete spaces are
  continuous.
* `PUnit.continuousSMul`: every action on the one-point space is continuous.
* `ContinuousSMul.of_discrete_left`: continuous scalar maps suffice for discrete scalars.
* `Int.instContinuousSMulUnits`: an action of `ℤˣ` by continuous maps is jointly continuous.
* `MulAction.isClosed_stabilizer_set`: stabilizers of clopen sets under a continuous action are
  closed; on a discrete space, all set stabilizers are.
* `IsCompact.isOpen_stabilizer`: stabilizers of compact open sets under a continuous action of a
  group with continuous inversion are open.
* `IsCompact.finite_orbit`: a compact open set has finitely many translates under a continuous
  action of a compact group.
* `IsOpen.finite_orbit`: under a compact group with separately continuous
  multiplication, a point with open stabilizer has a finite orbit.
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

/-- For discrete scalars, continuity of each scalar map implies joint continuity. -/
@[to_additive /-- For discrete translations, continuity of each translation implies joint
continuity. -/]
theorem ContinuousSMul.of_discrete_left {M X : Type*} [TopologicalSpace M]
    [DiscreteTopology M] [TopologicalSpace X] [SMul M X] [ContinuousConstSMul M X] :
    ContinuousSMul M X :=
  ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩

/-- A scalar action of the discrete space `ℤˣ` by continuous maps is jointly continuous. -/
instance (priority := 100) Int.instContinuousSMulUnits {X : Type*} [TopologicalSpace X]
    [SMul ℤˣ X] [ContinuousConstSMul ℤˣ X] : ContinuousSMul ℤˣ X :=
  ContinuousSMul.of_discrete_left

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

/-- A point with open stabilizer has a finite orbit under a compact group with separately
continuous multiplication. No topology on the space acted on is needed. -/
@[to_additive IsOpen.finite_addOrbit
/-- A point with open stabilizer has a finite orbit under a compact additive group
with separately continuous addition. No topology on the space acted on is needed. -/]
theorem IsOpen.finite_orbit {G X : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] [MulAction G X] {x : X}
    (h : IsOpen (MulAction.stabilizer G x : Set G)) : (MulAction.orbit G x).Finite :=
  (MulAction.finite_orbit_iff_finiteIndex_stabilizer x).2
    (OpenSubgroup.finiteIndex_toSubgroup ⟨MulAction.stabilizer G x, h⟩)

section CompactOpen

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {C : Set X}

/-- If a group with continuous inversion acts continuously on a space `X`, the stabilizer
`{g | g • C = C}` of a compact open set `C ⊆ X` is open. -/
@[to_additive IsCompact.isOpen_addStabilizer /-- If an additive group with continuous negation acts
continuously on a space `X`, the stabilizer `{g | g +ᵥ C = C}` of a compact open set `C ⊆ X` is
open. -/]
theorem IsCompact.isOpen_stabilizer [ContinuousInv G] (hC : IsCompact C) (hCo : IsOpen C) :
    IsOpen (MulAction.stabilizer G C : Set G) := by
  convert (hCo.isLocallyConstant_preimage_smul (G := G) hC).isOpen_fiber C using 1
  refine Set.ext fun g ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.ext_iff, Set.mem_preimage]
  exact MulAction.mem_stabilizer_set (a := g) (s := C)

/-- A compact open set has only finitely many translates under a compact group acting
continuously. The multiplication and the inversion of the group need not be continuous. -/
@[to_additive IsCompact.finite_addOrbit /-- A compact open set has only finitely many translates
under a compact additive group acting continuously. The addition and the negation of the group need
not be continuous. -/]
theorem IsCompact.finite_orbit [CompactSpace G] (hC : IsCompact C) (hCo : IsOpen C) :
    (MulAction.orbit G C).Finite := by
  refine (hCo.isLocallyConstant_preimage_smul_of_compactSpace (G := G) hC).range_finite.subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨g⁻¹, Set.preimage_smul_inv g C⟩

end CompactOpen

end Stabilizer
