/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.RieszRestriction
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

/-!
# Representing an invariant pairing on the fixed subspace

For a unitary action, the Riesz representative of an invariant functional is a fixed vector.
Thus a diagonal period that is invariant in its test argument under a level action is recovered by
pairing with a form at that level, even when the test vectors are not themselves fixed.
-/

public section

open InnerProductSpace
open scoped InnerProductSpace

namespace ContRepresentation

/-- A continuous test functional invariant under a unitary action is recovered on the entire
space by its Riesz representative on the finite-dimensional invariant subspace. The pairing
need only be continuous in the test variable at the chosen source vector. -/
theorem inner_rieszRestrict_invariants_left {𝕜 G E F : Type*} [RCLike 𝕜] [Group G]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [AddCommGroup F] [Module 𝕜 F]
    (π : ContRepresentation 𝕜 G E) [FiniteDimensional 𝕜 π.invariants] (hπ : π.IsUnitary)
    (B : F →ₗ⋆[𝕜] E →ₗ[𝕜] 𝕜) (v : F) (hv : Continuous (B v))
    (hB : ∀ g y, B v (π g y) = B v y) (y : E) :
    ⟪(π.invariants.rieszRestrict B v : E), y⟫_𝕜 = B v y := by
  let ℓ : StrongDual 𝕜 E := ⟨B v, hv⟩
  let w := (toDual 𝕜 E).symm ℓ
  have hw (z : E) : ⟪w, z⟫_𝕜 = B v z := toDual_symm_apply
  have hwfix : w ∈ π.invariants := by
    apply (π.mem_invariants w).mpr
    intro g
    apply ext_inner_right 𝕜
    intro z
    have hsurj := (hπ.toLinearIsometryEquiv g).surjective
    rw [hπ.coe_toLinearIsometryEquiv] at hsurj
    obtain ⟨z, rfl⟩ := hsurj z
    rw [hπ.inner_map_map, hw, hw, hB]
  apply (π.invariants.forall_inner_rieszRestrict_left_eq_iff B v).2 _ y
  intro z hz
  rw [← hw]
  exact (π.invariants.mem_orthogonal z).mp hz w hwfix

end ContRepresentation
