/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Lifting fixed points along equivariant homomorphisms

For a cover of the derived dual group with finite kernel, the preimage of the parameter
centralizer can be larger than the fixed subgroup upstairs. Their identity components agree:
apply `MonoidHom.connectedComponentIn_preimage_fixedPoints` at the identity to the lifted
adjoint action. The argument only requires a totally disconnected kernel.
-/

public section

open MulAction Set

namespace MonoidHom

variable {M G H : Type*} [Monoid M] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Monoid H] [MulAction M G] [ContinuousConstSMul M G] [MulAction M H]

/-- If a preconnected set lies over fixed points and contains a fixed point, the entire
set is fixed. Each displacement is constant because it varies continuously in the kernel. -/
theorem subset_fixedPoints_of_isPreconnected (f : G →* H) (hf : ∀ (m : M) x, f (m • x) = m • f x)
    (hk : IsTotallyDisconnected (f.ker : Set G)) {s : Set G} (hs : IsPreconnected s)
    (himage : MapsTo f s (fixedPoints M H)) {x : G} (hx : x ∈ s) (hfix : x ∈ fixedPoints M G) :
    s ⊆ fixedPoints M G := by
  intro y hy m
  let d : G → G := fun z ↦ z⁻¹ * (m • z)
  have hd : Continuous d := continuous_inv.mul (continuous_const_smul m)
  have hker : d '' s ⊆ (f.ker : Set G) := by
    rintro _ ⟨z, hz, rfl⟩
    change f (z⁻¹ * (m • z)) = 1
    rw [map_mul, hf, himage hz m, ← map_mul, inv_mul_cancel, map_one]
  have he := hk _ hker (hs.image d hd.continuousOn) (mem_image_of_mem d hy)
    (mem_image_of_mem d hx)
  exact (inv_mul_eq_one.mp (he.trans (by simp [d, hfix m]))).symm

/-- The component through a fixed lift in the preimage of the fixed locus coincides with
its component in the fixed locus upstairs. No topology on the target is required. -/
theorem connectedComponentIn_preimage_fixedPoints (f : G →* H)
    (hf : ∀ (m : M) x, f (m • x) = m • f x) (hk : IsTotallyDisconnected (f.ker : Set G))
    {x : G} (hx : x ∈ fixedPoints M G) :
    connectedComponentIn (f ⁻¹' fixedPoints M H) x = connectedComponentIn (fixedPoints M G) x := by
  have hsub : fixedPoints M G ⊆ f ⁻¹' fixedPoints M H := by
    intro y hy m
    rw [← hf, hy m]
  have hmem := mem_connectedComponentIn (hsub hx)
  refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    hmem ?_) (connectedComponentIn_mono x hsub)
  exact f.subset_fixedPoints_of_isPreconnected hf hk isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) hmem hx

end MonoidHom
