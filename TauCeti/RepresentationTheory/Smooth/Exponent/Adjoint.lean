/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Exponent
public import TauCeti.RepresentationTheory.Smooth.UOperator.Adjoint

import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# Exponents from invariant sesquilinear forms and `U`-operator eigenvectors

Let `ρ` be a smooth representation of a topological group `G` on a module `V` over a commutative
`⋆`-ring `A`, `C ≤ G` a compact subgroup of invertible pro-order, and `B : V →ₗ⋆[A] V →ₗ[A] A` a
`ρ`-invariant sesquilinear form. On `V^C`, `(U_t)^* (B w |_{V^C}) = B (U_{t⁻¹} w) |_{V^C}`, and
`B w` is an exponent for `(C, T, ξ)` iff `B w |_{V^C}` is a joint `ξ`-eigenvector of `(U_t)^*`.

Over a field `K`, any finite-dimensional `(U_t)^*`-stable subspace of `Dual K V^C` not annihilating
a joint `U_T`-eigenvector `y ∈ V^C` contains a nonzero joint `ξ`-eigenvector of `(U_t)^*`. With a
`⋆`-field and an anisotropic `ρ`-invariant sesquilinear form `B`, this turns a joint
`U_T`-eigenvector in a subrepresentation `W` with finite-dimensional `C`-invariants into an
exponent `B w` (`w ∈ W ∩ V^C`, `B w w ≠ 0`).

## Main results

* `Representation.dualMap_invariantsUOperator_comp_sesquilinear`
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

/-- For a `ρ`-invariant sesquilinear form `B` and `w ∈ V^C`, `B w : V →ₗ[A] A` is an exponent for
`(C, T, ξ)` iff its restriction to `V^C` is a joint `ξ`-eigenvector of `(U_t)^*` for `t ∈ T`. -/
theorem isExponent_sesquilinear_iff (B : V →ₗ⋆[A] V →ₗ[A] A)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (T : Submonoid G) (ξ : T →* A)
    (w : invariants (ρ.comp C.subtype)) :
    ρ.IsExponent C hC T ξ (B w) ↔
      ∀ t : T, (ρ.invariantsUOperator C hC t).dualMap
          ((B w).comp (invariants (ρ.comp C.subtype)).subtype) =
        ξ t • ((B w).comp (invariants (ρ.comp C.subtype)).subtype) := by
  rw [isExponent_iff]
  constructor
  · intro h t; ext z
    have hsa := isSelfAdjoint_smoothAverage (ρ.comp C.subtype) hC B (fun c ↦ hB c.val)
      (ρ t z) w.val
    simp only [LinearMap.flip_apply] at hsa
    simpa [LinearMap.dualMap_apply, coe_invariantsUOperator_apply, uOperator_apply, hsa,
      smoothAverage_apply_of_mem_invariants (ρ.comp C.subtype) hC w.property,
      smoothAverage_apply_of_mem_invariants (ρ.comp C.subtype) hC z.property] using h t z.val
  · intro h t v
    have htv := LinearMap.congr_fun (h t)
      ⟨smoothAverage (ρ.comp C.subtype) hC v, smoothAverage_apply_mem_invariants _ hC v⟩
    have hsa₁ := isSelfAdjoint_smoothAverage (ρ.comp C.subtype) hC B (fun c ↦ hB c.val)
      (ρ t (smoothAverage (ρ.comp C.subtype) hC v)) w.val
    have hsa₂ := isSelfAdjoint_smoothAverage (ρ.comp C.subtype) hC B (fun c ↦ hB c.val) v w.val
    simp only [LinearMap.flip_apply] at hsa₁ hsa₂
    simpa [LinearMap.dualMap_apply, coe_invariantsUOperator_apply, uOperator_apply, hsa₁, hsa₂,
      smoothAverage_apply_of_mem_invariants (ρ.comp C.subtype) hC w.property] using htv

end CommRing

section Field

variable {K G V : Type*} [Field K] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module K V]
  (ρ : Representation K G V) [IsSmooth ρ]
  (C : Subgroup G) [CompactSpace C] (hC : TauCeti.HasUnitProOrder K C)

/-- A finite-dimensional `(U_t)^*`-stable subspace `S` of `Dual K V^C` that does not annihilate a
joint `U_T`-eigenvector `y ∈ V^C` for a commuting family of `U`-operators contains a nonzero joint
`ξ`-eigenvector of `(U_t)^*`. -/
theorem exists_mem_dualMap_invariantsUOperator_eq_smul
    (T : Submonoid G)
    (hcomm : ∀ s t : T, Commute (ρ.invariantsUOperator C hC s) (ρ.invariantsUOperator C hC t))
    (S : Submodule K (Module.Dual K (invariants (ρ.comp C.subtype)))) [Module.Finite K S]
    (hS : ∀ t : T, ∀ φ ∈ S, (ρ.invariantsUOperator C hC t).dualMap φ ∈ S)
    (ξ : T →* K) {y : invariants (ρ.comp C.subtype)}
    (hy_eig : ∀ t : T, ρ.invariantsUOperator C hC t y = ξ t • y)
    (hSy : ∃ φ ∈ S, φ y ≠ 0) :
    ∃ φ ∈ S, φ ≠ 0 ∧ ∀ t : T, (ρ.invariantsUOperator C hC t).dualMap φ = ξ t • φ := by
  let _ : AddCommGroup S := S.addCommGroup
  let f (t : T) : Module.End K S := (ρ.invariantsUOperator C hC t).dualMap.restrict (hS t)
  let ev : S →ₗ[K] K := (Module.Dual.eval K _ y).comp S.subtype
  have hev (t : T) (φ : S) : ev (f t φ) = ξ t * ev φ := by
    simp [ev, f, LinearMap.dualMap_apply, hy_eig t, smul_eq_mul]
  have hf_comm (s t : T) : Commute (f s) (f t) := LinearMap.ext fun ⟨φ, _⟩ ↦ Subtype.ext <|
    LinearMap.ext fun z ↦ congrArg φ (LinearMap.congr_fun (hcomm t s).eq z)
  have hex : ∀ (n : ℕ) (U : Submodule K S), Module.finrank K U = n →
      (∀ t : T, ∀ φ ∈ U, f t φ ∈ U) → (∃ φ ∈ U, ev φ ≠ 0) →
      ∃ φ ∈ U, φ ≠ 0 ∧ ∀ t : T, f t φ = ξ t • φ := fun n ↦
    Nat.strong_induction_on n fun n ih U hdim hU ⟨φ₀, hφ₀U, hφ₀⟩ ↦ by
      let _ : AddCommGroup U := U.addCommGroup
      let fU (t : T) : Module.End K U := (f t).restrict (hU t)
      by_cases htop : ∀ t : T, Module.End.maxGenEigenspace (M := U) (fU t) (ξ t) = ⊤
      · have _ : Nontrivial U := ⟨⟨⟨φ₀, hφ₀U⟩, 0, fun h ↦ by
          have h0 : φ₀ = 0 := congrArg Subtype.val h; exact hφ₀ (h0 ▸ map_zero ev)⟩⟩
        obtain ⟨χ, φ, hφ_ne, hφ_eig⟩ := TauCeti.exists_jointEigenvector_of_pairwise_commute fU
          (fun s t _ ↦ LinearMap.restrict_commute (hf_comm s t) (hU s) (hU t))
          (fun t ↦ eq_top_iff.mpr ((htop t).symm.le.trans (le_iSup _ (ξ t))))
        refine ⟨φ, φ.property, Submodule.coe_eq_zero.not.mpr hφ_ne, fun t ↦ ?_⟩
        have hχ : χ t = ξ t := by_contra fun hne ↦ hφ_ne <| Submodule.disjoint_def.mp
          (Module.End.disjoint_genEigenspace (fU t) hne 1 ⊤) φ (hφ_eig t)
          ((htop t).ge Submodule.mem_top)
        simpa [fU, hχ] using congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp (hφ_eig t))
      · push Not at htop; obtain ⟨t₀, ht₀⟩ := htop
        let g : Module.End K U := fU t₀ - ξ t₀ • 1
        let P : Submodule K U := Module.End.maxGenEigenspace (M := U) (fU t₀) (ξ t₀)
        have hP_ne : ∃ u ∈ P, ev u ≠ 0 := by_contra fun hP0 ↦ hφ₀ <|
          ((LinearMap.isCompl_iSup_ker_pow_iInf_range_pow g).sup_eq_top ▸
            sup_le (iSup_le fun k u hu ↦ by_contra fun h ↦
              hP0 ⟨u, (Module.End.mem_maxGenEigenspace (fU t₀) (ξ t₀) u).mpr ⟨k, hu⟩, h⟩)
              ((iInf_le _ 1).trans (by rintro _ ⟨u, rfl⟩; simp [g, fU, hev])) :
            (⊤ : Submodule K U) ≤ (ev.comp U.subtype).ker) (x := ⟨φ₀, hφ₀U⟩) Submodule.mem_top
        obtain ⟨_, ⟨u, _, rfl⟩, hφ_ne, hφ_eig⟩ := ih _
          (by rw [← hdim, Submodule.finrank_map_subtype_eq]; exact Submodule.finrank_lt ht₀)
          (P.map U.subtype) rfl (by rintro t _ ⟨u, hu, rfl⟩; exact ⟨fU t u,
            Module.End.mapsTo_genEigenspace_of_comm
              (LinearMap.restrict_commute (hf_comm t₀ t) (hU t₀) (hU t)) (ξ t₀) ⊤ hu, rfl⟩)
          (let ⟨u, hu, h⟩ := hP_ne; ⟨u, ⟨u, hu, rfl⟩, h⟩)
        exact ⟨u, u.property, hφ_ne, hφ_eig⟩
  obtain ⟨φ, -, hφ_ne, hφ_eig⟩ := hex (Module.finrank K S) ⊤ (finrank_top K S)
    (fun _ _ _ ↦ Submodule.mem_top)
    (let ⟨φ, h1, h2⟩ := hSy; ⟨⟨φ, h1⟩, Submodule.mem_top, h2⟩)
  exact ⟨φ.val, φ.property, Submodule.coe_eq_zero.not.mpr hφ_ne,
    fun t ↦ congrArg Subtype.val (hφ_eig t)⟩

/-- An anisotropic `ρ`-invariant sesquilinear form `B` turns a nonzero joint `U_T`-eigenvector
`y ∈ W ∩ V^C` in a subrepresentation `W` with finite-dimensional `C`-invariants into a vector
`w ∈ W ∩ V^C` with `B w w ≠ 0` such that `B w` is an exponent for `(C, T, ξ)`. -/
theorem exists_isExponent_sesquilinear_of_uOperator_eigenvector [StarRing K]
    (B : V →ₗ⋆[K] V →ₗ[K] K) (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    (hB_aniso : ∀ v : V, v ≠ 0 → B v v ≠ 0) (W : Subrepresentation ρ)
    [Module.Finite K (W.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype)))]
    (T : Submonoid G)
    (hcomm : ∀ s t : T, Commute (ρ.invariantsUOperator C hC s) (ρ.invariantsUOperator C hC t))
    (ξ : T →* K) {y : V} (hyW : y ∈ W) (hy₀ : y ≠ 0) (hyC : y ∈ invariants (ρ.comp C.subtype))
    (hy_eig : ∀ t : T, ρ.uOperator C hC t y = ξ t • y) :
    ∃ w ∈ W, w ∈ invariants (ρ.comp C.subtype) ∧ B w w ≠ 0 ∧ ρ.IsExponent C hC T ξ (B w) := by
  let Φ := B.domRestrict₁₂ (invariants (ρ.comp C.subtype)) (invariants (ρ.comp C.subtype))
  let S := (W.toSubmodule.submoduleOf (invariants (ρ.comp C.subtype))).map Φ
  have hS (t : T) : ∀ φ ∈ S, (ρ.invariantsUOperator C hC t).dualMap φ ∈ S := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨ρ.invariantsUOperator C hC t⁻¹ w, ?_,
      (dualMap_invariantsUOperator_comp_sesquilinear ρ C hC B hB t w).symm⟩
    simpa [Submodule.submoduleOf, coe_invariantsUOperator_apply] using
      ρ.uOperator_apply_mem_subrepresentation C hC W t⁻¹ hw
  obtain ⟨_, ⟨w, hwW, rfl⟩, hφ_ne, hφ_eig⟩ :=
    exists_mem_dualMap_invariantsUOperator_eq_smul ρ C hC T hcomm S hS ξ
      (y := ⟨y, hyC⟩) (fun t ↦ Subtype.ext (by rw [coe_invariantsUOperator_apply]; exact hy_eig t))
      ⟨Φ ⟨y, hyC⟩, ⟨⟨y, hyC⟩, hyW, rfl⟩, hB_aniso y hy₀⟩
  have hw_ne : w.val ≠ 0 :=
    fun h ↦ hφ_ne (by ext z; simp [Φ, LinearMap.domRestrict₁₂_apply, h])
  exact ⟨w.val, hwW, w.property, hB_aniso w.val hw_ne,
    (isExponent_sesquilinear_iff ρ C hC B hB T ξ w).mpr hφ_eig⟩

end Field

end Representation
