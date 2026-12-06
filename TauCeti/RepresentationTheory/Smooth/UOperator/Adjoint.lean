/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic

/-!
# Adjoints of the `U_t` operators for an invariant sesquilinear form

Let `ρ` be a smooth representation of a topological group `G` (with separately continuous
multiplication) on a module `V` over a commutative `⋆`-ring `A`, let `C` be a compact subgroup of
`G` of invertible pro-order, and let `B : V →ₗ⋆[A] V →ₗ[A] A` be a `ρ`-invariant sesquilinear
form (`B (ρ g x) (ρ g y) = B x y`).

Since the averaging projector `e_C` is self-adjoint for `B`
(`Representation.isSelfAdjoint_smoothAverage`) and `ρ t` has adjoint `ρ t⁻¹`, the operator
`U_t = e_C ∘ ρ(t)` satisfies:

* `Representation.isAdjointPair_uOperator`:
  `(ρ t⁻¹ ∘ₗ e_C, U_t)` is a `B.flip`-adjoint pair, i.e. `B (U_t x) y = B x (ρ t⁻¹ (e_C y))`
  for all `x, y ∈ V`.
* `Representation.apply_uOperator_apply_eq_apply_uOperator_inv_of_mem_invariants`:
  `B (U_t x) y = B x (U_{t⁻¹} y)` for all `x, y ∈ V^C`.
* `Representation.dualMap_invariantsUOperator_comp_sesquilinear`:
  `(U_t)^* (B w |_{V^C}) = B (U_{t⁻¹} w) |_{V^C}` for `w ∈ V^C`.
* `Representation.dualMap_invariantsUOperator_mem_map_domRestrict₁₂`:
  the dual of `U_g` preserves the image of `W ∩ V^C` under `B`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from `src/Lib/LocalGL/SphericalChainLemma.lean` and
  `src/Lib/Adelic/Hecke/ClassSums.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

namespace Representation

variable {A G V : Type*} [CommRing A] [StarRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V]
  (ρ : Representation A G V) [IsSmooth ρ]
  (C : Subgroup G) [CompactSpace C] (hC : TauCeti.HasUnitProOrder A C)

/-- For a `ρ`-invariant sesquilinear form `B : V →ₗ⋆[A] V →ₗ[A] A`, `ρ t⁻¹ ∘ₗ e_C` and `U_t`
form an adjoint pair with respect to `B.flip`: `B x (ρ t⁻¹ (e_C y)) = B (U_t x) y` for all
`t ∈ G` and `x, y ∈ V`. -/
theorem isAdjointPair_uOperator (B : V →ₗ⋆[A] V →ₗ[A] A)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (t : G) :
    LinearMap.IsAdjointPair B.flip B.flip
      (ρ t⁻¹ ∘ₗ smoothAverage (ρ.comp C.subtype) hC) (ρ.uOperator C hC t) := by
  intro y x
  simp only [LinearMap.flip_apply, LinearMap.comp_apply, uOperator_apply]
  have hsa := isSelfAdjoint_smoothAverage (ρ.comp C.subtype) hC B (fun c ↦ hB c.val) y (ρ t x)
  simp only [LinearMap.flip_apply] at hsa
  rw [← hsa, ← hB t⁻¹ (ρ t x), inv_self_apply]

/-- On `C`-invariants `V^C`, the adjoint of `U_t` with respect to a `ρ`-invariant sesquilinear form
`B` is `U_{t⁻¹}`: `B (U_t x) y = B x (U_{t⁻¹} y)`. -/
theorem apply_uOperator_apply_eq_apply_uOperator_inv_of_mem_invariants (B : V →ₗ⋆[A] V →ₗ[A] A)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (t : G) {x y : V}
    (hx : x ∈ invariants (ρ.comp C.subtype)) (hy : y ∈ invariants (ρ.comp C.subtype)) :
    B (ρ.uOperator C hC t x) y = B x (ρ.uOperator C hC t⁻¹ y) := by
  have h1 := (isAdjointPair_uOperator ρ C hC B hB t y x).symm
  have hsa := isSelfAdjoint_smoothAverage (ρ.comp C.subtype) hC B (fun c ↦ hB c.val) (ρ t⁻¹ y) x
  simp only [LinearMap.flip_apply, LinearMap.comp_apply] at h1 hsa
  rw [h1, smoothAverage_apply_of_mem_invariants (ρ.comp C.subtype) hC hy, uOperator_apply,
    hsa, smoothAverage_apply_of_mem_invariants (ρ.comp C.subtype) hC hx]

/-- The dual of `U_t` on `V^C` sends the restricted form `B w |_{V^C}` to `B (U_{t⁻¹} w) |_{V^C}`
for any `ρ`-invariant sesquilinear form `B` and `w ∈ V^C`. -/
theorem dualMap_invariantsUOperator_comp_sesquilinear (B : V →ₗ⋆[A] V →ₗ[A] A)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (t : G) (w : invariants (ρ.comp C.subtype)) :
    (ρ.invariantsUOperator C hC t).dualMap ((B w).comp (invariants (ρ.comp C.subtype)).subtype) =
      (B (ρ.invariantsUOperator C hC t⁻¹ w)).comp (invariants (ρ.comp C.subtype)).subtype := by
  ext z
  simpa [LinearMap.dualMap_apply, coe_invariantsUOperator_apply] using
    (apply_uOperator_apply_eq_apply_uOperator_inv_of_mem_invariants ρ C hC B hB t⁻¹
      w.property z.property).symm

/-- The dual of `U_g` preserves the image of `W ∩ V^C` under a `ρ`-invariant sesquilinear form
`B`, because the adjoint of `U_g` on `V^C` is `U_{g⁻¹}`. -/
theorem dualMap_invariantsUOperator_mem_map_domRestrict₁₂
    {ρ : Representation A G V} [IsSmooth ρ] {C : Subgroup G} [CompactSpace C]
    {hC : TauCeti.HasUnitProOrder A C}
    {W : Subrepresentation ρ} {B : V →ₗ⋆[A] V →ₗ[A] A}
    (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (g : G)
    {φ : Module.Dual A (invariants (ρ.comp C.subtype))}
    (hφ : φ ∈ (W.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype))).map
      (B.domRestrict₁₂ (invariants (ρ.comp C.subtype)) (invariants (ρ.comp C.subtype)))) :
    (ρ.invariantsUOperator C hC g).dualMap φ ∈
      (W.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype))).map
        (B.domRestrict₁₂ (invariants (ρ.comp C.subtype)) (invariants (ρ.comp C.subtype))) := by
  obtain ⟨w, hw, rfl⟩ := hφ
  refine ⟨ρ.invariantsUOperator C hC g⁻¹ w,
    ρ.invariantsUOperator_apply_mem_submoduleOf C hC W g⁻¹ hw, ?_⟩
  ext z
  simp only [LinearMap.domRestrict₁₂_apply, LinearMap.dualMap_apply]
  simpa [coe_invariantsUOperator_apply] using
    ρ.apply_uOperator_apply_eq_apply_uOperator_inv_of_mem_invariants C hC B hB_inv
      g⁻¹ w.property z.property

end Representation
