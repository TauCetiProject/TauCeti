/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Basic
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants

/-!
# Adjoints of the `U_t` operators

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

The same holds for the pairing of `V` with its smooth dual `V^∨`, over any commutative ring:

* `Representation.coe_uOperator_smoothDual_apply`: `(U_t l) v = l (ρ t⁻¹ v)` for `l ∈ V^∨` and
  `v ∈ V^C`.
* `Representation.invariantsUOperator_smoothDual_pow_apply_eq_zero`: if `l ∈ V^∨` is `C`-invariant
  and `l ∘ ρ (t ^ k)` vanishes on `V^C`, then `U_{t⁻¹} ^ k` kills `l`, provided that `C` splits for
  `t⁻¹` as in `Representation.invariantsUOperator_pow`.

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

section SmoothDual

open Module

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] (ρ : Representation A G V) [IsSmooth ρ]
  (C : Subgroup G) [CompactSpace C] (hC : TauCeti.HasUnitProOrder A C)

omit [IsSmooth ρ] in
/-- On `C`-invariant vectors, the operator `U_t` of the smooth dual is the transpose of `ρ t⁻¹`:
`(U_t l) v = l (ρ t⁻¹ v)`. -/
theorem coe_uOperator_smoothDual_apply (t : G) (l : ρ.dual.smoothVectors.toSubmodule) {v : V}
    (hv : v ∈ invariants (ρ.comp C.subtype)) :
    ((ρ.smoothDual.uOperator C hC t l : ρ.dual.smoothVectors.toSubmodule) : Dual A V) v =
      (l : Dual A V) (ρ t⁻¹ v) := by
  have h := map_smoothAverage_of_forall_apply_eq (ρ.smoothDual.comp C.subtype) hC
    (Dual.eval A V v ∘ₗ ρ.dual.smoothVectors.toSubmodule.subtype)
    (v := ρ.smoothDual t l) fun c ↦ by
      simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
        Submodule.subtype_apply, Dual.eval_apply]
      rw [smoothDual_apply_coe]
      exact congrArg _ (hv c⁻¹)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, Dual.eval_apply] at h
  rw [uOperator_apply, h, smoothDual_apply_coe]

omit [IsSmooth ρ] in
/-- Let `ρ` be smooth on `C`, suppose that every `c ∈ C` factors as `c = x * y` with `t⁻¹ x t ∈ C`
and `tʲ y t⁻ʲ ∈ C` for all `j`, and let `l` be a smooth linear form that is invariant under `C`. If
`l ∘ ρ (t ^ k)` vanishes on `V^C`, then the `k`-th power of the operator `U_{t⁻¹}` of the smooth
dual kills `l`. -/
theorem invariantsUOperator_smoothDual_pow_apply_eq_zero [IsSmooth (ρ.comp C.subtype)] {t : G}
    (h : ∀ c ∈ C, ∃ x y : G, c = x * y ∧ t⁻¹ * x * t ∈ C ∧ ∀ j : ℕ, t ^ j * y * (t ^ j)⁻¹ ∈ C)
    {l : ρ.dual.smoothVectors.toSubmodule}
    (hl : l ∈ invariants (V := ρ.dual.smoothVectors.toSubmodule) (ρ.smoothDual.comp C.subtype))
    {k : ℕ} (hk : ∀ v ∈ invariants (ρ.comp C.subtype), (l : Dual A V) (ρ (t ^ k) v) = 0) :
    (ρ.smoothDual.invariantsUOperator C hC t⁻¹ ^ k) ⟨l, hl⟩ = 0 := by
  rw [invariantsUOperator_pow (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual C hC
    (fun j c hc ↦
      let ⟨x, y, hxy, hx, hy⟩ := h c hc
      ⟨x, y, hxy, by simpa using hx, by simpa using hy j⟩) k]
  refine Subtype.ext ?_
  rw [coe_invariantsUOperator_apply, ZeroMemClass.coe_zero]
  have hmem := ρ.smoothDual.uOperator_apply_mem_invariants C hC (t⁻¹ ^ k) l
  -- A form fixed by `C` is zero if it vanishes on `V^C`.
  refine ρ.smoothDual_ext_of_invariants C hC
    (fun u hu ↦ mem_stabilizer_smoothDual_iff.1 (mem_invariants_comp_subtype_iff.1 hmem hu))
    (fun _ _ _ ↦ by simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply]) fun v hv ↦ ?_
  have hv' : v ∈ invariants (ρ.comp C.subtype) := fun u ↦ hv u u.property
  rw [ρ.coe_uOperator_smoothDual_apply C hC _ l hv', inv_pow, inv_inv, hk v hv',
    ZeroMemClass.coe_zero, LinearMap.zero_apply]

end SmoothDual

end Representation
