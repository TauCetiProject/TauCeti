/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Spanning sets from dense linear images

A linear map with dense range in a finite-dimensional Hausdorff space sends spanning sets to
spanning sets over the larger field. This works even when the map is only linear over a smaller
ring, as with rational coordinates in a Euclidean space.
-/

public section

/-- A dense-range linear map sends a spanning set to a spanning set over the larger field in a
finite-dimensional Hausdorff target. -/
theorem DenseRange.span_image_eq_top {R 𝕜 E F : Type*} [Semiring R]
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [SMul R 𝕜]
    [AddCommMonoid E] [Module R E] [AddCommGroup F] [Module R F] [Module 𝕜 F]
    [IsScalarTower R 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [T2Space F]
    [ContinuousSMul 𝕜 F] [FiniteDimensional 𝕜 F] {f : E →ₗ[R] F} (hf : DenseRange f)
    {t : Set E} (ht : Submodule.span R t = ⊤) : Submodule.span 𝕜 (f '' t) = ⊤ := by
  have himage := Submodule.image_span_subset_span f t
  rw [ht, Submodule.top_coe, Set.image_univ] at himage
  let P := Submodule.span 𝕜 (f '' t)
  have hd : Dense (P : Set F) := hf.mono (himage.trans (Submodule.span_subset_span R 𝕜 _))
  exact SetLike.coe_injective (P.isClosed_of_finiteDimensional.dense_iff.mp hd)
