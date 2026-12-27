/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.Connected.Basic
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Topology.Connected.Clopen

/-!
# Globalizing the frontier condition for orbit-type pieces

Let a group `G` act on a topological space `M`, and let `A ⊆ M`. The **orbit-type piece** of a
point `x₀` in `A` is the set `{y ∈ A | G_y is conjugate to G_{x₀}}`. The frontier condition between
these pieces says that if a connected component of the piece of `y` meets the closure of the piece
of `x₀`, then it lies in that closure.

This file reduces the frontier condition to a local one. By
`TauCeti.connectedComponentIn_subset_closure_setOf_stabilizer_eq_map_conj_of_forall_exists_isOpen`
it suffices that every point `z` of `A` has an open neighbourhood `U` in which, for points `x₀`
and `x` of `A` with `G_x` conjugate to `G_z`, the point `x` lies in the closure of the piece of
`x₀`.

**Proof.** Let `y` lie in the closure of the piece of `x₀`, and let `z` be a point of the piece of
`y` in that closure, with neighbourhood `U` as above. Since `z` lies in the closure of the piece of
`x₀`, some point `x₁` of that piece lies in `U`, and the piece of `x₁` is that of `x₀`. Every point
`x` of the piece of `y` in `U` has `G_x` conjugate to `G_z`, so it lies in the closure of the piece
of `x₁`. Hence the points of the piece of `y` in the closure of the piece of `x₀` form a subset
which is closed, and open in the piece of `y`; it contains the whole connected component of `y`
(`IsClosed.connectedComponentIn_subset_of_mem_nhdsWithin`).

The local condition is supplied, for the orbit-type pieces of the preimage of a coadjoint orbit
under the moment map of a proper Hamiltonian action, by the Marle–Guillemin–Sternberg local model
(`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.OrbitType.Frontier.Global`).
-/

public section

open Set Topology MulAction

namespace TauCeti

variable {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M]

/-- **Globalization of the frontier condition for orbit-type pieces.** Let `A` be a subset of a
space `M` acted on by `G`. Suppose that every point `z` of `A` has an open neighbourhood `U` in
which, for points `x₀` and `x` of `A` with `G_x` conjugate to `G_z`, the point `x` lies in the
closure of the orbit-type piece `{y ∈ A | G_y is conjugate to G_{x₀}}` of `x₀`. Then a connected
component of an orbit-type piece of `A` that meets the closure of another piece lies in that
closure. -/
theorem connectedComponentIn_subset_closure_setOf_stabilizer_eq_map_conj_of_forall_exists_isOpen
    {A : Set M}
    (hA : ∀ z ∈ A, ∃ U : Set M, IsOpen U ∧ z ∈ U ∧
      ∀ x₀ ∈ U, x₀ ∈ A → ∀ x ∈ U, x ∈ A →
        (∃ g : G, stabilizer G x = (stabilizer G z).map (MulAut.conj g).toMonoidHom) →
        x ∈ closure {y ∈ A |
          ∃ g : G, stabilizer G y = (stabilizer G x₀).map (MulAut.conj g).toMonoidHom})
    {x₀ y : M} (hy : y ∈ closure {z ∈ A |
      ∃ g : G, stabilizer G z = (stabilizer G x₀).map (MulAut.conj g).toMonoidHom}) :
    connectedComponentIn {z ∈ A |
        ∃ g : G, stabilizer G z = (stabilizer G y).map (MulAut.conj g).toMonoidHom} y ⊆
      closure {z ∈ A |
        ∃ g : G, stabilizer G z = (stabilizer G x₀).map (MulAut.conj g).toMonoidHom} := by
  refine isClosed_closure.connectedComponentIn_subset_of_mem_nhdsWithin
    (fun z ⟨⟨hzA, g₁, hg₁⟩, hz⟩ ↦ ?_) hy
  obtain ⟨U, hU, hzU, hUcl⟩ := hA z hzA
  -- Some point `x₁` of the piece of `x₀` lies in `U`; its piece is that of `x₀`.
  obtain ⟨x₁, hx₁U, hx₁A, g₂, hg₂⟩ := mem_closure_iff.1 hz U hU hzU
  refine mem_nhdsWithin.2 ⟨U, hU, hzU, fun x ⟨hxU, hxA, g, hg⟩ ↦ ?_⟩
  -- `G_x = g G_y g⁻¹` and `G_z = g₁ G_y g₁⁻¹`, so `G_x` is conjugate to `G_z`.
  have hxz : stabilizer G x = (stabilizer G z).map (MulAut.conj (g * g₁⁻¹)).toMonoidHom := by
    rw [hg₁, Subgroup.map_conj_map_conj, mul_assoc, inv_mul_cancel, mul_one, hg]
  refine closure_mono ?_ (hUcl x₁ hx₁U hx₁A x hxU hxA ⟨_, hxz⟩)
  rintro w ⟨hwA, k, hk⟩
  exact ⟨hwA, k * g₂, by rw [hk, hg₂, Subgroup.map_conj_map_conj]⟩

end TauCeti
