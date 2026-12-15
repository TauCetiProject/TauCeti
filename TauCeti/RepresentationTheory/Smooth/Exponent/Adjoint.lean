/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Exponent
public import TauCeti.RepresentationTheory.Smooth.UOperator.Adjoint

import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
import TauCeti.RepresentationTheory.Smooth.Exponent.UOperator

/-!
# Exponents from invariant sesquilinear forms and `U`-operator eigenvectors

Let `ρ` be a smooth representation of a topological group `G` on a module `V` over a commutative
`⋆`-ring `A`, `C ≤ G` a compact subgroup of invertible pro-order, and `B : V →ₗ⋆[A] V →ₗ[A] A` a
`C`-invariant sesquilinear form. For `w ∈ V^C`, `B w` is an exponent for `(C, T, ξ)` if and only if
its restriction `B w |_{V^C}` lies in the joint `ξ`-eigenspace of `(U_t)^*` for `t ∈ T`
(`Representation.isExponent_sesquilinear_iff`).

Over a field `K`, for a submonoid `T ≤ G`, any finite-dimensional `(U_t)^*`-stable subspace
`S ≤ Dual K V^C` on which the operators `(U_t)^*` (`t ∈ T`) commute pairwise and which does not
annihilate a joint `U_T`-eigenvector `y ∈ V^C` contains a nonzero joint `ξ`-eigenvector of
`(U_t)^*` (`Representation.exists_mem_dualMap_invariantsUOperator_eq_smul`). Over a `⋆`-field
when the operators `U_t` (`t ∈ T`) commute pairwise on `V^C` and `B` is a `ρ`-invariant
sesquilinear form anisotropic on `W ∩ V^C`, this turns a nonzero joint `U_T`-eigenvector in a
subrepresentation `W` with finite-dimensional `C`-invariants into an exponent `B w`
(`w ∈ W ∩ V^C`, `B w w ≠ 0`).

## Main results

* `Representation.isExponent_sesquilinear_iff`
* `Representation.exists_mem_dualMap_invariantsUOperator_eq_smul`
* `Representation.exists_isExponent_sesquilinear_of_uOperator_eigenvector`

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* Adapted from `src/Lib/LocalGL/Iwahori/SortedExponents.lean`
  (`New.IsIwahoriEigen.exists_isExponent`) in grh-lean
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Representation

section CommRing

variable {A G V : Type*} [CommRing A] [StarRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V]
  (ρ : Representation A G V) [IsSmooth ρ]
  (C : Subgroup G) [CompactSpace C] (hC : TauCeti.HasUnitProOrder A C)

/-- For a `C`-invariant sesquilinear form `B` and `w ∈ V^C`, `B w : V →ₗ[A] A` is an exponent for
`(C, T, ξ)` iff its restriction to `V^C` lies in the joint `ξ`-eigenspace of `(U_t)^*` for
`t ∈ T`. -/
theorem isExponent_sesquilinear_iff (B : V →ₗ⋆[A] V →ₗ[A] A)
    (hB : ∀ (c : C) x y, B (ρ c x) (ρ c y) = B x y) (T : Submonoid G) (ξ : T →* A)
    (w : invariants (ρ.comp C.subtype)) :
    ρ.IsExponent C hC T ξ (B w) ↔
      ∀ t : T, (ρ.invariantsUOperator C hC t).dualMap
          ((B w).comp (invariants (ρ.comp C.subtype)).subtype) =
        ξ t • ((B w).comp (invariants (ρ.comp C.subtype)).subtype) := by
  constructor
  · intro h t
    ext z
    exact h.map_invariantsUOperator t z
  · rw [isExponent_iff]
    have havg (v : V) : B w.val (smoothAverage (ρ.comp C.subtype) hC v) = B w.val v := by
      have hsa := isSelfAdjoint_smoothAverage (ρ.comp C.subtype) hC B hB v w.val
      simp only [LinearMap.flip_apply] at hsa
      rw [hsa, smoothAverage_apply_of_mem_invariants (ρ.comp C.subtype) hC w.property]
    intro h t v
    have htv := LinearMap.congr_fun (h t)
      ⟨smoothAverage (ρ.comp C.subtype) hC v, smoothAverage_apply_mem_invariants _ hC v⟩
    simpa [LinearMap.dualMap_apply, coe_invariantsUOperator_apply, uOperator_apply, havg] using htv

end CommRing

section Field

variable {K G V : Type*} [Field K] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) [IsSmooth ρ]
  (C : Subgroup G) [CompactSpace C] (hC : TauCeti.HasUnitProOrder K C)

/-- A finite-dimensional `(U_t)^*`-stable subspace `S` of `Dual K V^C` on which the operators
`(U_t)^*` (`t ∈ T`) commute pairwise and which does not annihilate a joint `U_T`-eigenvector
`y ∈ V^C` contains a nonzero joint `ξ`-eigenvector of `(U_t)^*`. -/
theorem exists_mem_dualMap_invariantsUOperator_eq_smul
    (T : Submonoid G)
    (S : Submodule K (Module.Dual K (invariants (ρ.comp C.subtype)))) [Module.Finite K S]
    (hS : ∀ t : T, ∀ φ ∈ S, (ρ.invariantsUOperator C hC t).dualMap φ ∈ S)
    (hcomm : ∀ s t : T, ∀ φ ∈ S,
      (ρ.invariantsUOperator C hC s).dualMap ((ρ.invariantsUOperator C hC t).dualMap φ) =
        (ρ.invariantsUOperator C hC t).dualMap ((ρ.invariantsUOperator C hC s).dualMap φ))
    (ξ : T →* K) {y : invariants (ρ.comp C.subtype)}
    (hy_eig : ∀ t : T, ρ.invariantsUOperator C hC t y = ξ t • y)
    (hSy : ∃ φ ∈ S, φ y ≠ 0) :
    ∃ φ ∈ S, φ ≠ 0 ∧ ∀ t : T, (ρ.invariantsUOperator C hC t).dualMap φ = ξ t • φ :=
  TauCeti.exists_mem_ne_zero_forall_apply_eq_smul_of_linearMap
    (f := fun t : T ↦ (ρ.invariantsUOperator C hC t).dualMap) hS hcomm (η := fun t ↦ ξ t)
    (L := Module.Dual.eval K _ y) hSy fun t φ _ ↦ by
      simp [Module.Dual.eval_apply, LinearMap.dualMap_apply, hy_eig t]

/-- When the `U`-operators for `T` commute pairwise on `V^C`, a `ρ`-invariant sesquilinear form `B`
anisotropic on `W ∩ V^C` turns a nonzero joint `U_T`-eigenvector `y ∈ W` in a subrepresentation
`W` with finite-dimensional `C`-invariants into a vector `w ∈ W ∩ V^C` with `B w w ≠ 0` such that
`B w` is an exponent for `(C, T, ξ)`. -/
theorem exists_isExponent_sesquilinear_of_uOperator_eigenvector [StarRing K]
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    (W : Subrepresentation ρ)
    (hB_aniso : ∀ v ∈ W, v ∈ invariants (ρ.comp C.subtype) → v ≠ 0 → B v v ≠ 0)
    [Module.Finite K (W.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype)))]
    (T : Submonoid G)
    (hcomm : ∀ s t : T, Commute (ρ.invariantsUOperator C hC s) (ρ.invariantsUOperator C hC t))
    (ξ : T →* K) {y : V} (hyW : y ∈ W) (hy₀ : y ≠ 0)
    (hy_eig : ∀ t : T, ρ.uOperator C hC t y = ξ t • y) :
    ∃ w ∈ W, w ∈ invariants (ρ.comp C.subtype) ∧ B w w ≠ 0 ∧ ρ.IsExponent C hC T ξ (B w) := by
  have hyC : y ∈ invariants (ρ.comp C.subtype) := by
    have h1 := hy_eig 1
    simp only [map_one, one_smul] at h1
    exact h1 ▸ ρ.uOperator_apply_mem_invariants C hC 1 y
  let Φ := B.domRestrict₁₂ (invariants (ρ.comp C.subtype)) (invariants (ρ.comp C.subtype))
  let S := (W.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype))).map Φ
  have hS (t : T) : ∀ φ ∈ S, (ρ.invariantsUOperator C hC t).dualMap φ ∈ S := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨ρ.invariantsUOperator C hC t⁻¹ w, ?_,
      (dualMap_invariantsUOperator_comp_sesquilinear ρ C hC B hB t w).symm⟩
    simpa [Submodule.submoduleOf, coe_invariantsUOperator_apply] using
      ρ.uOperator_apply_mem_subrepresentation C hC W t⁻¹ hw
  have hcommS : ∀ s t : T, ∀ φ ∈ S,
      (ρ.invariantsUOperator C hC s).dualMap ((ρ.invariantsUOperator C hC t).dualMap φ) =
        (ρ.invariantsUOperator C hC t).dualMap ((ρ.invariantsUOperator C hC s).dualMap φ) :=
    fun s t φ _ ↦ LinearMap.ext fun z ↦ congrArg φ (LinearMap.congr_fun (hcomm t s).eq z)
  obtain ⟨_, ⟨w, hwW, rfl⟩, hφ_ne, hφ_eig⟩ :=
    exists_mem_dualMap_invariantsUOperator_eq_smul ρ C hC T S hS hcommS ξ
      (y := ⟨y, hyC⟩) (fun t ↦ Subtype.ext (by rw [coe_invariantsUOperator_apply]; exact hy_eig t))
      ⟨Φ ⟨y, hyC⟩, ⟨⟨y, hyC⟩, hyW, rfl⟩, hB_aniso y hyW hyC hy₀⟩
  have hw_ne : w.val ≠ 0 :=
    fun h ↦ hφ_ne (by ext z; simp [Φ, LinearMap.domRestrict₁₂_apply, h])
  exact ⟨w.val, hwW, w.property, hB_aniso w.val hwW w.property hw_ne,
    (isExponent_sesquilinear_iff ρ C hC B (fun c ↦ hB c.val) T ξ w).mpr hφ_eig⟩

end Field

end Representation
