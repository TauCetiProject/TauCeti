/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Recognising the model spaces `C₀(I, E)` by coordinates

For a discrete index type `I`, the model space `C₀(I, E)` consists of the families `I → E`
tending to zero along the cofinite filter, with the supremum norm. A normed module `M` is
identified with it as soon as it carries linear coordinates `f i : M →ₗ[R] E` such that

* the coordinates of each point tend to zero along the cofinite filter,
* the norm of a point is the supremum of the norms of its coordinates, and
* every family tending to zero is the family of coordinates of some point.

`ZeroAtInftyContinuousMap.coordEquiv` is the resulting linear isometry `M ≃ₗᵢ[R] C₀(I, E)`. It
transfers to `M` the completeness of `C₀(I, E)` (when `E` is complete) and, for `E = R`, its
orthonormal basis of coordinate vectors.

## References

* P. Schneider, *Nonarchimedean Functional Analysis*, Springer, 2002, §10.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

variable {I R E M : Type*} [TopologicalSpace I] [DiscreteTopology I] [Semiring R]
  [SeminormedAddCommGroup E] [Module R E] [ContinuousConstSMul R E] [NormedAddCommGroup M]
  [Module R M] (f : I → M →ₗ[R] E) (hnorm : ∀ x, ‖x‖ = ⨆ i, ‖f i x‖)
  (hf : ∀ x, Tendsto (fun i ↦ f i x) cofinite (𝓝 0))
  (hsurj : ∀ a : I → E, Tendsto a cofinite (𝓝 0) → ∃ x, ∀ i, f i x = a i)

/-- **Coordinate isometries.** Let `f i` be linear coordinate maps on a normed module `M` whose
values at each point tend to zero along the cofinite filter. If the norm of `M` is the supremum of
the norms of the coordinates, and every family tending to zero is the family of coordinates of
some point, then the coordinates identify `M` isometrically with `C₀(I, E)`. -/
noncomputable def coordEquiv : M ≃ₗᵢ[R] C₀(I, E) :=
  .ofSurjective
    { toFun x := mkOfDiscrete (fun i ↦ f i x) (hf x)
      map_add' x y := by ext i; simp
      map_smul' r x := by ext i; simp
      norm_map' x := by simp [norm_eq_iSup_norm, hnorm x] }
    fun a ↦ by
      obtain ⟨x, hx⟩ := hsurj a a.tendsto_cofinite
      exact ⟨x, by ext i; simpa using hx i⟩

/-- The coordinate isometry sends a point to its family of coordinates. -/
@[simp]
theorem coordEquiv_apply (x : M) (i : I) : coordEquiv f hnorm hf hsurj x i = f i x :=
  congrFun (coe_mkOfDiscrete _ (hf x)) i

/-- The inverse of the coordinate isometry sends a family to the point with those coordinates. -/
@[simp]
theorem coordEquiv_symm_apply (a : C₀(I, E)) (i : I) :
    f i ((coordEquiv f hnorm hf hsurj).symm a) = a i := by
  rw [← coordEquiv_apply f hnorm hf hsurj, LinearIsometryEquiv.apply_symm_apply]

end ZeroAtInftyContinuousMap
