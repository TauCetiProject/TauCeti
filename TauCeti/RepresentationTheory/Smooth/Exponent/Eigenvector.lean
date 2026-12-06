/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.RepresentationTheory.Smooth.Exponent.UOperator

import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
import TauCeti.RepresentationTheory.Smooth.UOperator.Adjoint

/-!
# Joint `U`-operator eigenvectors from nonvanishing exponents

An exponent `ℓ : V →ₗ[K] W` for `(C, T, ξ)` acts on `V^C` as a joint `ξ`-eigenmap for the
`U`-operators (`Representation.IsExponent.map_invariantsUOperator`). Over an arbitrary field `K`
and target `K`-module `W`, Fitting decomposition on a minimal stable subspace extracts a nonzero
joint `ξ`-eigenvector from any finite-dimensional `U_T`-stable subspace `S ≤ V^C` on which the
`U_t` commute and `ℓ` does not vanish.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean`
  (`New.exists_sorted_isIwahoriEigen_of_diagGL_smul`, `New.IsIwahoriEigen.exists_isExponent`).
-/

public section

namespace Representation

section SmoothExponent
variable {K G V W : Type*} [Field K] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {ρ : Representation K G V} [IsSmooth ρ]
  {C : Subgroup G} [CompactSpace C] {hC : TauCeti.HasUnitProOrder K C}
  {T : Submonoid G} {ξ : T →* K} {ℓ : V →ₗ[K] W}

/-- An exponent `ℓ` for `(C, T, ξ)` nonvanishing on a finite-dimensional `U_T`-stable subspace
`S ≤ V^C` with commuting `U`-operators yields a nonzero joint `ξ`-eigenvector in `S`. -/
theorem IsExponent.exists_invariantsUOperator_eigenvector (hℓ : IsExponent ρ C hC T ξ ℓ)
    {S : Submodule K (invariants (ρ.comp C.subtype))} [Module.Finite K S]
    (hS : ∀ t : T, ∀ v ∈ S, ρ.invariantsUOperator C hC t v ∈ S)
    (hcomm : ∀ s t : T, ∀ v ∈ S, ρ.invariantsUOperator C hC s (ρ.invariantsUOperator C hC t v) =
      ρ.invariantsUOperator C hC t (ρ.invariantsUOperator C hC s v))
    (hℓ_ne : ∃ v ∈ S, ℓ v ≠ 0) :
    ∃ y ∈ S, y ≠ 0 ∧ ∀ t : T, ρ.invariantsUOperator C hC t y = ξ t • y :=
  TauCeti.exists_mem_ne_zero_forall_apply_eq_smul_of_linearMap hS hcomm
    (L := ℓ.comp (invariants (ρ.comp C.subtype)).subtype) hℓ_ne
    (fun t v _ ↦ hℓ.map_invariantsUOperator t v)

/-- For a subrepresentation `W₀` with finite-dimensional `C`-invariants on which the `U_t` commute,
any `x ∈ W₀` with `ℓ x ≠ 0` yields a nonzero `y ∈ W₀ ∩ V^C` with `U_t y = ξ t • y` for all `t`. -/
theorem IsExponent.exists_uOperator_eigenvector_of_subrepresentation
    (hℓ : IsExponent ρ C hC T ξ ℓ) (W₀ : Subrepresentation ρ)
    [Module.Finite K (W₀.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype)))]
    (hcomm : ∀ s t : T, ∀ v ∈ W₀, v ∈ invariants (ρ.comp C.subtype) →
      ρ.uOperator C hC s (ρ.uOperator C hC t v) = ρ.uOperator C hC t (ρ.uOperator C hC s v))
    {x : V} (hxW : x ∈ W₀) (hx_ne : ℓ x ≠ 0) :
    ∃ y ∈ W₀, y ≠ 0 ∧ y ∈ invariants (ρ.comp C.subtype) ∧
      ∀ t : T, ρ.uOperator C hC t y = ξ t • y := by
  let S : Submodule K (invariants (ρ.comp C.subtype)) :=
    W₀.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype))
  have hmem : ∀ v : invariants (ρ.comp C.subtype), v ∈ S ↔ (v : V) ∈ W₀ := fun v ↦ by
    simp only [S, Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
      Subrepresentation.mem_toSubmodule]
  obtain ⟨y, hyS, hy_ne, hy_eig⟩ := hℓ.exists_invariantsUOperator_eigenvector
    (S := S)
    (fun t v hv ↦ (hmem _).mpr <| by
      rw [coe_invariantsUOperator_apply]
      exact ρ.uOperator_apply_mem_subrepresentation C hC W₀ t ((hmem v).mp hv))
    (fun s t v hv ↦ Subtype.ext <| by
      simp only [coe_invariantsUOperator_apply]
      exact hcomm s t v.val ((hmem v).mp hv) v.property)
    ⟨⟨_, smoothAverage_apply_mem_invariants (ρ.comp C.subtype) hC x⟩,
      (hmem _).mpr <| Subrepresentation.mem_res.mp <|
        smoothAverage_apply_mem (ρ.comp C.subtype) hC (W₀.res C.subtype)
          (Subrepresentation.mem_res.mpr hxW),
      by rwa [hℓ.map_smoothAverage]⟩
  exact ⟨y.val, (hmem y).mp hyS, fun h0 ↦ hy_ne (Subtype.ext h0), y.property, fun t ↦ by
    simpa only [coe_invariantsUOperator_apply, SetLike.val_smul] using
      congrArg Subtype.val (hy_eig t)⟩

end SmoothExponent

section DualExponent

open Module

section CommRing

variable {K G V : Type*} [CommRing K] [StarRing K]
  [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module K V]
  {ρ : Representation K G V} [IsSmooth ρ]
  {C : Subgroup G} [CompactSpace C] {hC : TauCeti.HasUnitProOrder K C}

/-- If `w ∈ V^C` and `B w` restricted to `V^C` is a joint eigenvector of the dual operators
`(U_t)*` (`t ∈ T`) with character `ξ`, then `B w` is an exponent for `ξ` (requiring only
`C`-invariance of `B`). -/
theorem isExponent_of_dualMap_invariantsUOperator
    {T : Submonoid G} {ξ : T →* K}
    {B : V →ₗ⋆[K] V →ₗ[K] K} (hB_inv : ∀ (c : C) (x y : V), B (ρ c x) (ρ c y) = B x y)
    {w : invariants (ρ.comp C.subtype)}
    (hw_eig : ∀ t : T,
      (ρ.invariantsUOperator C hC t).dualMap
        (B.domRestrict₁₂ (invariants (ρ.comp C.subtype)) (invariants (ρ.comp C.subtype)) w) =
      ξ t • B.domRestrict₁₂ (invariants (ρ.comp C.subtype)) (invariants (ρ.comp C.subtype)) w) :
    IsExponent ρ C hC T ξ (B w) := by
  rw [isExponent_iff]
  intro t v
  have h1 := LinearMap.congr_fun (hw_eig t) ⟨_, smoothAverage_apply_mem_invariants _ hC v⟩
  have hsa₁ := isSelfAdjoint_smoothAverage (ρ.comp C.subtype) hC B hB_inv
    (ρ t (smoothAverage (ρ.comp C.subtype) hC v)) w
  have hsa₂ := isSelfAdjoint_smoothAverage (ρ.comp C.subtype) hC B hB_inv v w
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
  have hy_sub : (⟨y, hy_inv⟩ : Inv) ∈ W.toSubmodule.submoduleOf Inv :=
    (W.mem_toSubmodule_submoduleOf_iff).mpr hyW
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
  have hw_mem : (w : V) ∈ W := (W.mem_toSubmodule_submoduleOf_iff).mp hwW
  have hw_ne : (w : V) ≠ 0 := fun h ↦ hw₀ (by ext z; simp [LinearMap.domRestrict₁₂_apply, h])
  exact ⟨w, hw_mem, w.property, hB_aniso w hw_mem w.property hw_ne,
    isExponent_of_dualMap_invariantsUOperator (fun c ↦ hB_inv c.val) hw_eig⟩

end DualExponent

end Representation
