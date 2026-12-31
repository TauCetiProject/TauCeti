/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.MulOpposite
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.ConnectedComponents

/-!
# The stabilizer of a connected component

Let a group `G` act by continuous maps on a topological space `X`. It permutes the connected
components of `X`, and an element of `G` stabilizes a component as soon as it carries one of its
points into it (`ConnectedComponents.mem_stabilizer_of_mk_eq`). If the orbit map `g ↦ g • x` of a
point `x` is continuous, the identity component of `G` stabilizes the component of `x`
(`ConnectedComponents.connectedComponent_one_subset_stabilizer`), and if the components of `G` are
open, so is the stabilizer (`ConnectedComponents.isOpen_stabilizer`). This holds at every point if
the action is jointly continuous. The rest of the file is about right actions.

Let a group `G` act on the right on a topological space `X`, as a left action of `Gᵐᵒᵖ`,
`x ↦ x · g = op g • x`, by continuous maps. Each right translation then permutes the connected
components of `X` (`ConnectedComponents.instMulActionOfContinuousConstSMul`). The
**component stabilizer** of a point `x₀` (`TauCeti.componentStabilizer`) is the subgroup of the
`g ∈ G` whose right translation carries `x₀` into its own connected component, that is, the
stabilizer of the component of `x₀` for this action. Right translation by such a `g` preserves
the component, and this can be detected at any point of it
(`TauCeti.smul_mem_connectedComponent_iff`, stated for any action by continuous maps).

When the orbit map `g ↦ x₀ · g` is continuous, for instance when the action is jointly continuous,
the component stabilizer contains the identity component `G⁰`
(`TauCeti.connectedComponent_one_subset_componentStabilizer`). It is all of `G` when `X` is
preconnected (`TauCeti.componentStabilizer_eq_top`).

A locally constant function `ε : X → D` into a left-cancellative monoid which is equivariant
along a homomorphism `χ : G →* D`, `ε(x · g) = ε(x) χ(g)`, bounds the component stabilizer: `χ`
is trivial on it (`IsLocallyConstant.componentStabilizer_le_ker`), since `ε` is constant on the
component of `x₀`. For instance, a principal bundle with structure group `O(n)` and an orientation
`ε(x · g) = ε(x) det g` has component stabilizers inside `SO(n)`.

## Main definitions

* `TauCeti.componentStabilizer`: the subgroup of the `g ∈ G` with `x₀ · g` in the connected
  component of `x₀`.

## Main results

* `ConnectedComponents.mem_stabilizer_of_mk_eq`: if `x` and `g • x` both lie in the component `c`,
  then `g` stabilizes `c`.
* `ConnectedComponents.connectedComponent_one_subset_stabilizer`: if the orbit map of `x` is
  continuous, the identity component of `G` stabilizes the component of `x`.
* `ConnectedComponents.isOpen_stabilizer`: if moreover the components of `G` are open, the
  stabilizer of the component of `x` is open.
* `TauCeti.smul_mem_connectedComponent_iff`: a continuous map `x ↦ c • x` carries the component
  of `x₀` into itself as soon as it carries one of its points into it.
* `TauCeti.mem_componentStabilizer_of_mem_connectedComponent`: if `w` and `w · g` both lie in the
  component of `x₀`, then `g` lies in the component stabilizer of `x₀`.
* `TauCeti.connectedComponent_one_subset_componentStabilizer`: if the orbit map of `x₀` is
  continuous, the identity component of `G` lies in the component stabilizer of `x₀`.
* `IsLocallyConstant.componentStabilizer_le_ker`: a homomorphism `χ` along which some
  locally constant function is equivariant is trivial on every component stabilizer.
-/

public section

open MulOpposite Set

namespace ConnectedComponents

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- An element of `G` carrying a point of the component `c` into `c` stabilizes `c`. -/
theorem mem_stabilizer_of_mk_eq {c : ConnectedComponents X} {g : G} {x : X} (hx : mk x = c)
    (hgx : mk (g • x) = c) : g ∈ MulAction.stabilizer G c := by
  rw [MulAction.mem_stabilizer_iff, ← hx, smul_mk, hgx, hx]

/-- If the orbit map of `x` is continuous, for instance if the action is jointly continuous, the
connected component of `1` in `G` stabilizes the connected component of `x`. -/
theorem connectedComponent_one_subset_stabilizer [TopologicalSpace G] (x : X)
    (hx : Continuous fun g : G ↦ g • x := by fun_prop) :
    connectedComponent (1 : G) ⊆ MulAction.stabilizer G (mk x) := fun g hg ↦ by
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, smul_mk, coe_eq_coe']
  simpa using hx.image_connectedComponent_subset 1 (mem_image_of_mem _ hg)

/-- Let the connected components of `G` be open. If the orbit map of `x` is continuous, for instance
if the action is jointly continuous, the stabilizer of the connected component of `x` is open. -/
theorem isOpen_stabilizer [TopologicalSpace G] [DiscreteTopology (ConnectedComponents G)] (x : X)
    (hx : Continuous fun g : G ↦ g • x := by fun_prop) :
    IsOpen (MulAction.stabilizer G (mk x) : Set G) := by
  -- Whether `g` stabilizes the component of `x` depends only on the component of `g`.
  convert (isOpen_discrete (hx.connectedComponentsMap ⁻¹' {mk x})).preimage continuous_coe using 1
  ext g
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, smul_mk, mem_preimage, mem_preimage,
    Continuous.connectedComponentsMap_mk, mem_singleton_iff]

end ConnectedComponents

namespace TauCeti

section SMul

variable {M X : Type*} [TopologicalSpace X] [SMul M X] [ContinuousConstSMul M X]

/-- A continuous map `x ↦ c • x` carries the connected component of a point into the connected
component of its image. -/
theorem smul_mem_connectedComponent {x y : X} (h : y ∈ connectedComponent x) (c : M) :
    c • y ∈ connectedComponent (c • x) :=
  (continuous_const_smul c).image_connectedComponent_subset x (mem_image_of_mem _ h)

/-- **A continuous map `x ↦ c • x` carries the component of `x₀` into itself as soon as it
carries one of its points into it.** -/
theorem smul_mem_connectedComponent_iff {x₀ y : X} (hy : y ∈ connectedComponent x₀) (c : M) :
    c • y ∈ connectedComponent x₀ ↔ c • x₀ ∈ connectedComponent x₀ := by
  have hy' := smul_mem_connectedComponent hy c
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [connectedComponent_eq h, ← connectedComponent_eq hy']
    exact mem_connectedComponent
  · rwa [connectedComponent_eq h]

end SMul

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction Gᵐᵒᵖ X]

section ConstSMul

variable [ContinuousConstSMul Gᵐᵒᵖ X]

variable (G) in
/-- The **component stabilizer** of a point `x₀` for a right action of `G` by continuous maps: the
subgroup of the `g ∈ G` such that `x₀ · g` lies in the connected component of `x₀`, that is, whose
right translation preserves this component. It is the stabilizer of the component of `x₀` for the
induced action on `ConnectedComponents X`. -/
noncomputable def componentStabilizer (x₀ : X) : Subgroup G :=
  (MulAction.stabilizer Gᵐᵒᵖ (ConnectedComponents.mk x₀)).unop

/-- Membership in the component stabilizer: `x₀ · g` lies in the connected component of `x₀`. -/
@[simp]
theorem mem_componentStabilizer_iff {x₀ : X} {g : G} :
    g ∈ componentStabilizer G x₀ ↔ op g • x₀ ∈ connectedComponent x₀ := by
  rw [componentStabilizer, Subgroup.mem_unop, MulAction.mem_stabilizer_iff,
    ConnectedComponents.smul_mk, ConnectedComponents.coe_eq_coe']

/-- **The component stabilizer is detected at any point of the component**: if `w` and `w · g`
both lie in the connected component of `x₀`, then `g` lies in the component stabilizer of `x₀`. -/
theorem mem_componentStabilizer_of_mem_connectedComponent {x₀ w : X}
    (hw : w ∈ connectedComponent x₀) {g : G} (hg : op g • w ∈ connectedComponent x₀) :
    g ∈ componentStabilizer G x₀ := by
  rw [componentStabilizer, Subgroup.mem_unop]
  exact ConnectedComponents.mem_stabilizer_of_mk_eq
    (ConnectedComponents.coe_eq_coe'.2 hw) (ConnectedComponents.coe_eq_coe'.2 hg)

/-- **Over a preconnected space the component stabilizer is the whole group.** -/
@[simp]
theorem componentStabilizer_eq_top [PreconnectedSpace X] (x₀ : X) :
    componentStabilizer G x₀ = ⊤ :=
  eq_top_iff.2 fun g _ ↦ by
    simp [PreconnectedSpace.connectedComponent_eq_univ]

/-- **An equivariant locally constant function bounds the component stabilizer.** If a locally
constant function `ε : X → D` into a left-cancellative monoid satisfies `ε(x · g) = ε(x) χ(g)`
for a homomorphism `χ : G →* D`, then `χ` is trivial on the component stabilizer of every point
`x₀`: for `g` in it, `x₀ · g` lies in the component of `x₀`, on which `ε` is constant, so
`ε(x₀) χ(g) = ε(x₀)`. -/
theorem _root_.IsLocallyConstant.componentStabilizer_le_ker {D : Type*} [LeftCancelMonoid D]
    {χ : G →* D} {ε : X → D} (hε : IsLocallyConstant ε)
    (hεχ : ∀ x (g : G), ε (op g • x) = ε x * χ g) (x₀ : X) :
    componentStabilizer G x₀ ≤ χ.ker := fun g hg ↦ by
  have h := hε.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (mem_componentStabilizer_iff.1 hg) mem_connectedComponent
  rw [hεχ] at h
  exact MonoidHom.mem_ker.2 (mul_eq_left.1 h)

/-- **The identity component of `G` stabilizes the component of `x₀`** for a right action by
continuous maps such that the orbit map `g ↦ x₀ · g` is continuous, for instance for a jointly
continuous one: the orbit map carries the connected set `G⁰` into the component of `x₀ · 1 = x₀`. -/
theorem connectedComponent_one_subset_componentStabilizer [TopologicalSpace G] (x₀ : X)
    (hx₀ : Continuous fun g : G ↦ op g • x₀ := by fun_prop) :
    connectedComponent (1 : G) ⊆ componentStabilizer G x₀ := fun g hg ↦ by
  have hop : op g ∈ connectedComponent (1 : Gᵐᵒᵖ) := by
    rw [← op_one]
    exact continuous_op.image_connectedComponent_subset 1 (mem_image_of_mem _ hg)
  rw [SetLike.mem_coe, componentStabilizer, Subgroup.mem_unop]
  exact ConnectedComponents.connectedComponent_one_subset_stabilizer x₀
    (hx₀.comp continuous_unop) hop

end ConstSMul

end TauCeti
