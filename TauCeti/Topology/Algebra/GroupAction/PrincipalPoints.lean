/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Connected.Clopen

/-!
# Points of locally constant orbit type

Let a group `G` act on a topological space `M`. The *orbit type* of a point `x` is the conjugacy
class of its stabilizer `G_x`; the stabilizer of a translate `g • x` is the conjugate
`g G_x g⁻¹`, so the orbit type is constant along orbits. This file studies the set
`TauCeti.MulAction.principalPoints G M` of the points `x` near which the orbit type is constant:
every point `y` near `x` has a translate `g • y` with stabilizer exactly `G_x`.

These are the points on the principal orbits of the action, in the local sense. For a proper smooth
action of a Lie group they are exactly the points whose stabilizer is locally minimal, and they
form a dense open set
(`ProperSMul.mem_principalPoints_iff`, `ProperSMul.dense_principalPoints`, in
`TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType.Principal`). This file proves the facts that
need no structure beyond continuity of the action.

* **Openness.** The set of principal points is open
  (`TauCeti.MulAction.isOpen_principalPoints`): if the orbit type is constant on a neighbourhood
  of `x`, it is constant on a neighbourhood of every point of that neighbourhood.
* **Invariance.** When `G` acts by homeomorphisms, `g • x` is principal exactly when `x` is
  (`TauCeti.MulAction.smul_mem_principalPoints_iff`).
* **Constancy on connected sets.** The relation "`x` and `y` have conjugate stabilizers" is an
  equivalence relation whose classes are open in the set of principal points. So on a preconnected
  set of principal points all stabilizers are conjugate
  (`TauCeti.MulAction.exists_stabilizer_smul_eq_of_isPreconnected`): the orbit type is constant on
  each connected component of the set of principal points.

## Main definitions

* `TauCeti.MulAction.principalPoints G M`: the points near which the orbit type is constant.

## Main results

* `TauCeti.MulAction.isOpen_principalPoints`: the principal points form an open set.
* `TauCeti.MulAction.smul_mem_principalPoints_iff`: it is invariant under the action.
* `TauCeti.MulAction.exists_stabilizer_smul_eq_of_isPreconnected`: on a preconnected set of
  principal points all stabilizers are conjugate.

## References

* G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972,
  Chapter IV, § 3 (principal orbits).
* J. J. Duistermaat and J. A. C. Kolk, *Lie Groups*, Universitext, Springer, 2000, § 2.8
  (principal orbits of proper actions).
-/

public section

open Filter MulAction Set Topology

namespace TauCeti.MulAction

variable (G M : Type*) [Group G] [MulAction G M] [TopologicalSpace M]

/-- The **principal points** of an action of `G` on `M`, in the local sense: the points `x` near
which the orbit type is constant, that is, every point `y` near `x` has a translate `g • y` whose
stabilizer is exactly the stabilizer `G_x` of `x`. -/
def principalPoints : Set M :=
  {x | ∀ᶠ y in 𝓝 x, ∃ g : G, stabilizer G (g • y) = stabilizer G x}

variable {G M}

theorem mem_principalPoints {x : M} :
    x ∈ principalPoints G M ↔ ∀ᶠ y in 𝓝 x, ∃ g : G, stabilizer G (g • y) = stabilizer G x :=
  Iff.rfl

omit [TopologicalSpace M] in
/-- Conjugacy of stabilizers is transitive: if `G_(g • y) = G_x` and `G_(h • z) = G_y`, then
`G_((g * h) • z) = G_x`. -/
private theorem stabilizer_mul_smul_eq {x y z : M} {g h : G}
    (hg : stabilizer G (g • y) = stabilizer G x) (hh : stabilizer G (h • z) = stabilizer G y) :
    stabilizer G ((g * h) • z) = stabilizer G x := by
  rw [mul_smul, stabilizer_smul_eq_stabilizer_map_conj g (h • z), hh,
    ← stabilizer_smul_eq_stabilizer_map_conj, hg]

omit [TopologicalSpace M] in
/-- Conjugacy of stabilizers is symmetric: if `G_(g • y) = G_x`, then `G_(g⁻¹ • x) = G_y`. -/
private theorem stabilizer_inv_smul_eq {x y : M} {g : G}
    (hg : stabilizer G (g • y) = stabilizer G x) : stabilizer G (g⁻¹ • x) = stabilizer G y := by
  rw [stabilizer_smul_eq_stabilizer_map_conj, ← hg, ← stabilizer_smul_eq_stabilizer_map_conj,
    inv_smul_smul]

/-- **The principal points form an open set.** If every point of a neighbourhood `U` of `x` has
a stabilizer conjugate to `G_x`, then every point of `U` has a stabilizer conjugate to that of any
other point of `U`. -/
theorem isOpen_principalPoints : IsOpen (principalPoints G M) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  filter_upwards [hx.eventually_nhds] with y hy
  filter_upwards [hy] with z ⟨g, hg⟩
  -- `G_(g • z) = G_x` and `G_(h • y) = G_x` for some `h`, so `G_((h⁻¹ * g) • z) = G_y`.
  obtain ⟨h, hh⟩ := hy.self_of_nhds
  exact ⟨h⁻¹ * g, stabilizer_mul_smul_eq (stabilizer_inv_smul_eq hh) hg⟩

/-- **The principal points are invariant under the action.** For an action by homeomorphisms, a
translate `g • x` is a principal point exactly when `x` is. -/
@[simp]
theorem smul_mem_principalPoints_iff [ContinuousConstSMul G M] (g : G) {x : M} :
    g • x ∈ principalPoints G M ↔ x ∈ principalPoints G M := by
  -- It suffices to show that translates of principal points are principal.
  suffices h : ∀ (g : G) (x : M), x ∈ principalPoints G M → g • x ∈ principalPoints G M from
    ⟨fun hx ↦ inv_smul_smul g x ▸ h g⁻¹ _ hx, h g x⟩
  intro g x hx
  -- Points near `g • x` are translates `g • y` of points `y` near `x`.
  have hcont : Tendsto (fun y ↦ g⁻¹ • y) (𝓝 (g • x)) (𝓝 x) := by
    simpa only [inv_smul_smul] using (continuous_const_smul g⁻¹).tendsto (g • x)
  filter_upwards [hcont.eventually hx] with y ⟨h, hh⟩
  refine ⟨g * h * g⁻¹, ?_⟩
  rw [mul_smul, mul_smul, stabilizer_smul_eq_stabilizer_map_conj g, hh,
    ← stabilizer_smul_eq_stabilizer_map_conj]

/-- **The orbit type is constant on connected sets of principal points.** If `s` is a preconnected
set of principal points, then any two points `x, y ∈ s` have conjugate stabilizers: some
translate `g • y` has stabilizer exactly `G_x`. -/
theorem exists_stabilizer_smul_eq_of_isPreconnected {s : Set M} (hs : IsPreconnected s)
    (hsP : s ⊆ principalPoints G M) {x y : M} (hx : x ∈ s) (hy : y ∈ s) :
    ∃ g : G, stabilizer G (g • y) = stabilizer G x := by
  refine hs.induction₂ (fun x y ↦ ∃ g : G, stabilizer G (g • y) = stabilizer G x)
    (fun z hz ↦ ?_) (fun _ _ _ _ _ _ ⟨g, hg⟩ ⟨h, hh⟩ ↦ ⟨g * h, stabilizer_mul_smul_eq hg hh⟩)
    (fun _ _ _ _ ⟨g, hg⟩ ↦ ⟨g⁻¹, stabilizer_inv_smul_eq hg⟩) hx hy
  exact nhdsWithin_le_nhds (hsP hz)

end TauCeti.MulAction
