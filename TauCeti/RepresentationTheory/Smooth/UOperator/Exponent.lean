/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.RepresentationTheory.Smooth.Exponent
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic

import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
import TauCeti.RepresentationTheory.Smooth.UOperator.Adjoint

/-!
# Exponents from `U_t`-eigenvectors of unitary smooth representations

Let `ρ` be a smooth representation of a topological group `G` on a vector space `V` over a
`⋆`-field `K`, equipped with a `ρ`-invariant sesquilinear form `B : V →ₗ⋆[K] V →ₗ[K] K`, let `C`
be a compact subgroup of `G` of invertible pro-order, and let `T` be a submonoid of `G` whose
operators `U_t = e_C ∘ ρ(t)` commute on `V^C`.

If `W` is a subrepresentation of `ρ` whose `C`-invariants are finite-dimensional, `B` is
anisotropic on `W ∩ V^C`, and `y ∈ W ∩ V^C` is a nonzero joint eigenvector of `U_t` (`t ∈ T`) with
character `ξ : T →* K`, then `W ∩ V^C` contains a vector `w` with `B w w ≠ 0` such that `B w` is
an exponent for `ξ` (`Representation.exists_isExponent_of_uOperator_eigenvector`).

## Main results

* `Representation.dualMap_invariantsUOperator_mem_map_domRestrict₁₂`: the dual of `U_g` preserves
  the image of `W ∩ V^C` under a `ρ`-invariant sesquilinear form `B`.
* `Representation.isExponent_of_dualMap_invariantsUOperator`: if `B w` restricted to `V^C` is a
  joint eigenvector of the dual `U_t` operators with character `ξ`, then `B w` is an exponent.
* `Representation.exists_isExponent_of_uOperator_eigenvector`: a nonzero `U_t`-eigenvector in a
  subrepresentation with finite-dimensional `C`-invariants yields an exponent `B w` with
  `B w w ≠ 0`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic PBC), `src/Lib/LocalGL/Iwahori/SortedExponents.lean`
(`New.IsIwahoriEigen.exists_isExponent`), generalised from `GL_N(F)` and the pro-`p` Iwahori
subgroup to an arbitrary topological group `G`, compact subgroup `C`, and anisotropic invariant
sesquilinear form `B`.
-/

public section

namespace Representation

open Module

section CommRing

variable {K G V : Type*} [CommRing K] [StarRing K]
  [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module K V]
  {ρ : Representation K G V} [IsSmooth ρ]
  {C : Subgroup G} [CompactSpace C] {hC : TauCeti.HasUnitProOrder K C}

/-- The dual of `U_g` preserves the image of `W ∩ V^C` under a `ρ`-invariant sesquilinear form
`B`, because the adjoint of `U_g` on `V^C` is `U_{g⁻¹}`. -/
theorem dualMap_invariantsUOperator_mem_map_domRestrict₁₂
    {W : Subrepresentation ρ} {B : V →ₗ⋆[K] V →ₗ[K] K}
    (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (g : G)
    {φ : Dual K (invariants (ρ.comp C.subtype))}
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

/-- If `w ∈ V^C` and `B w` restricted to `V^C` is a joint eigenvector of the dual operators
`(U_t)*` (`t ∈ T`) with character `ξ`, then `B w` is an exponent for `ξ`. -/
theorem isExponent_of_dualMap_invariantsUOperator
    {T : Submonoid G} {ξ : T →* K}
    {B : V →ₗ⋆[K] V →ₗ[K] K} (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    {w : invariants (ρ.comp C.subtype)}
    (hw_eig : ∀ t : T,
      (ρ.invariantsUOperator C hC t).dualMap
        (B.domRestrict₁₂ (invariants (ρ.comp C.subtype)) (invariants (ρ.comp C.subtype)) w) =
      ξ t • B.domRestrict₁₂ (invariants (ρ.comp C.subtype)) (invariants (ρ.comp C.subtype)) w) :
    IsExponent ρ C hC T ξ (B w) := by
  rw [isExponent_iff]
  intro t v
  have h1 := LinearMap.congr_fun (hw_eig t) ⟨_, smoothAverage_apply_mem_invariants _ hC v⟩
  have hsa₁ := isSelfAdjoint_smoothAverage (ρ.comp C.subtype) hC B (fun c ↦ hB_inv c.val)
    (ρ t (smoothAverage (ρ.comp C.subtype) hC v)) w
  have hsa₂ := isSelfAdjoint_smoothAverage (ρ.comp C.subtype) hC B (fun c ↦ hB_inv c.val) v w
  simp only [LinearMap.dualMap_apply, LinearMap.domRestrict₁₂_apply,
    coe_invariantsUOperator_apply, uOperator_apply, LinearMap.smul_apply, smul_eq_mul] at h1
  simp only [LinearMap.flip_apply,
    smoothAverage_apply_of_mem_invariants _ hC w.property] at hsa₁ hsa₂
  calc
    B w (ρ t (smoothAverage (ρ.comp C.subtype) hC v))
        = B w (smoothAverage (ρ.comp C.subtype) hC
            (ρ t (smoothAverage (ρ.comp C.subtype) hC v))) := hsa₁.symm
    _ = ξ t * B w (smoothAverage (ρ.comp C.subtype) hC v) := h1
    _ = ξ t • B w v := by rw [hsa₂, smul_eq_mul]

end CommRing

variable {K G V : Type*} [Field K] [StarRing K]
  [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module K V]
  {ρ : Representation K G V} [IsSmooth ρ]
  {C : Subgroup G} [CompactSpace C] {hC : TauCeti.HasUnitProOrder K C}
  {T : Submonoid G} {ξ : T →* K}

/-- Let `B : V →ₗ⋆[K] V →ₗ[K] K` be a `ρ`-invariant sesquilinear form on a smooth representation
`ρ` over a `⋆`-field `K`, anisotropic on `W ∩ V^C`, and suppose the operators `U_t` (`t ∈ T`)
commute on `V^C`. If `W` is a subrepresentation with finite-dimensional `C`-invariants containing a
nonzero `y` with `U_t y = ξ t • y` for all `t ∈ T` (which in particular forces `y ∈ V^C` at
`t = 1`), then there is `w ∈ W ∩ V^C` with `B w w ≠ 0` such that `B w` is an exponent for `ξ`. -/
theorem exists_isExponent_of_uOperator_eigenvector
    {W : Subrepresentation ρ}
    [Module.Finite K (W.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype)))]
    {B : V →ₗ⋆[K] V →ₗ[K] K} (hB_inv : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    (hB_aniso : ∀ z ∈ W, z ∈ invariants (ρ.comp C.subtype) → z ≠ 0 → B z z ≠ 0)
    (hcomm : ∀ s t : T, Commute (ρ.invariantsUOperator C hC s) (ρ.invariantsUOperator C hC t))
    {y : V} (hyW : y ∈ W) (hy₀ : y ≠ 0)
    (hy_eig : ∀ t : T, ρ.uOperator C hC t y = ξ t • y) :
    ∃ w ∈ W, w ∈ invariants (ρ.comp C.subtype) ∧ B w w ≠ 0 ∧ IsExponent ρ C hC T ξ (B w) := by
  have hy_inv : y ∈ invariants (ρ.comp C.subtype) := by
    have h1 : ρ.uOperator C hC 1 y = y := by simpa using hy_eig 1
    rw [← h1]
    exact ρ.uOperator_apply_mem_invariants C hC 1 y
  let Inv : Submodule K V := invariants (ρ.comp C.subtype)
  let S : Submodule K (Dual K Inv) :=
    (W.toSubmodule.submoduleOf Inv).map (B.domRestrict₁₂ Inv Inv)
  have hstable (t : T) : ∀ φ ∈ S, (ρ.invariantsUOperator C hC t).dualMap φ ∈ S :=
    fun _ hφ ↦ dualMap_invariantsUOperator_mem_map_domRestrict₁₂ hB_inv t hφ
  have hdual_comm (s t : T) (φ : Dual K Inv) (_ : φ ∈ S) :
      (ρ.invariantsUOperator C hC s).dualMap ((ρ.invariantsUOperator C hC t).dualMap φ) =
        (ρ.invariantsUOperator C hC t).dualMap ((ρ.invariantsUOperator C hC s).dualMap φ) := by
    ext z
    simp only [LinearMap.dualMap_apply]
    exact congrArg φ (LinearMap.congr_fun (hcomm t s).eq z)
  let ev : Dual K Inv →ₗ[K] K := LinearMap.applyₗ ⟨y, hy_inv⟩
  have hy_sub : (⟨y, hy_inv⟩ : Inv) ∈ W.toSubmodule.submoduleOf Inv := by
    simpa only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
      Subrepresentation.mem_toSubmodule] using hyW
  have hev_ne : ∃ φ ∈ S, ev φ ≠ 0 :=
    ⟨B.domRestrict₁₂ Inv Inv ⟨y, hy_inv⟩, ⟨⟨y, hy_inv⟩, hy_sub, rfl⟩,
      by simpa [ev, LinearMap.domRestrict₁₂_apply] using hB_aniso y hyW hy_inv hy₀⟩
  have hev_eig (t : T) (φ : Dual K Inv) (_ : φ ∈ S) :
      ev ((ρ.invariantsUOperator C hC t).dualMap φ) = ξ t • ev φ := by
    have hU : ρ.invariantsUOperator C hC t ⟨y, hy_inv⟩ = ξ t • ⟨y, hy_inv⟩ :=
      Subtype.ext (by simpa [coe_invariantsUOperator_apply] using hy_eig t)
    simp only [ev, LinearMap.applyₗ_apply_apply, LinearMap.dualMap_apply, hU, map_smul]
  obtain ⟨_, ⟨w, hwW, rfl⟩, hw₀, hw_eig⟩ :=
    TauCeti.exists_mem_ne_zero_forall_apply_eq_smul_of_linearMap
      hstable hdual_comm hev_ne hev_eig
  have hw_mem : (w : V) ∈ W := by
    simpa only [SetLike.mem_coe, Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
      Subrepresentation.mem_toSubmodule] using hwW
  have hw_ne : (w : V) ≠ 0 := fun h ↦ hw₀ (by ext z; simp [LinearMap.domRestrict₁₂_apply, h])
  exact ⟨w, hw_mem, w.property, hB_aniso w hw_mem w.property hw_ne,
    isExponent_of_dualMap_invariantsUOperator hB_inv hw_eig⟩

end Representation
