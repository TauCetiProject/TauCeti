/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.LinearAlgebra.Span.Pi
import TauCeti.RingTheory.Ideal.Operations.Pi
import TauCeti.RingTheory.LocalRing.Module

/-!
# Coordinatewise reduction to the residue field

Reduction on a product of copies of a local ring `R` is a surjective semilinear map
`IsLocalRing.residuePi R ι : (ι → R) →ₛₗ[residue R] (ι → ResidueField R)`
(`residuePi_surjective`). For a finite product its kernel is `𝔪 • ⊤` (`ker_residuePi`), so inverse
images under reduction identify residue subspaces with the submodules containing `𝔪 • ⊤`.

Consequently a homomorphism `R → S` to a local ring that reflects units, which need not be
surjective, reflects spanning families of vectors
(`RingHom.span_range_comp_eq_top_iff_of_isLocalHom`).

## Provenance

* sqrt-of-2, [Tau Ceti PR #51046](https://github.com/TauCetiProject/TauCeti/pull/51046):
  earlier formalization of this map, whose approach is followed here.
-/

public section

open scoped Pointwise

namespace IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] {ι : Type*}

variable (R ι) in
/-- The coordinatewise residue map on a product of copies of a commutative local ring. -/
noncomputable def residuePi : (ι → R) →ₛₗ[residue R] (ι → ResidueField R) :=
  (residue R).toSemilinearMap.compLeftSemilinear ι

/-- Coordinatewise reduction applies the residue homomorphism in each coordinate. -/
@[simp]
theorem residuePi_apply (x : ι → R) (i : ι) : residuePi R ι x i = residue R (x i) :=
  LinearMap.compLeftSemilinear_apply _ x i

/-- As a function, coordinatewise reduction is postcomposition with the residue homomorphism. -/
theorem coe_residuePi : ⇑(residuePi R ι) = (residue R ∘ ·) :=
  funext fun x ↦ funext (residuePi_apply x)

/-- Every vector over the residue field lifts. -/
theorem residuePi_surjective : Function.Surjective (residuePi R ι) := by
  rw [coe_residuePi]
  exact residue_surjective.comp_left

/-- A vector with finitely many coordinates reduces to zero exactly when it lies in
`maximalIdeal R • ⊤`. -/
@[simp]
theorem ker_residuePi [Finite ι] : LinearMap.ker (residuePi R ι) = maximalIdeal R • ⊤ := by
  rw [Submodule.smul_top_eq_pi]
  ext x
  simp [LinearMap.mem_ker, funext_iff, residue_eq_zero_iff]

end IsLocalRing

open TauCeti.IsLocalRing in
/-- Let `f : R → S` be a homomorphism to a local ring that reflects units, not necessarily
surjective, so that `R` is local too. Vectors `U i` of `R^κ`, for a finite type `κ`, span
`R^κ` if and only if their images span `S^κ`. -/
theorem RingHom.span_range_comp_eq_top_iff_of_isLocalHom {R S ι κ : Type*} [CommRing R]
    [CommRing S] [IsLocalRing S] [_root_.Finite κ] (f : R →+* S) [IsLocalHom f] {U : ι → κ → R} :
    Submodule.span S (Set.range fun i ↦ f ∘ U i) = ⊤ ↔ Submodule.span R (Set.range U) = ⊤ := by
  refine ⟨fun h ↦ ?_, Submodule.span_range_comp_eq_top f⟩
  have := f.domain_isLocalRing
  have := Fintype.ofFinite κ
  classical
  rw [span_eq_top_iff_span_image_residue_eq_top, ← Set.range_comp] at h ⊢
  -- otherwise a nonzero linear form `φ` over the residue field of `R` vanishes on the reductions
  -- of the `U i`, and so does its extension `ψ` to the residue field of `S`
  by_contra hne
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let F := IsLocalRing.ResidueField.map f
  let ψ := Fintype.linearCombination (IsLocalRing.ResidueField S) fun j ↦ F (φ (Pi.single j 1))
  have hφF (v : κ → R) : ψ (IsLocalRing.residue S ∘ f ∘ v) = F (φ (IsLocalRing.residue R ∘ v)) := by
    rw [LinearMap.pi_apply_eq_sum_univ φ]
    simp [ψ, F, Fintype.linearCombination_apply, ← Pi.single_apply, Pi.single_comm]
  have hψ : ψ = 0 := LinearMap.ext_on_range h fun i ↦ by
    simpa [hφF] using hle (Submodule.subset_span ⟨i, rfl⟩)
  refine hφ (LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_)
  have := LinearMap.congr_fun hψ (Pi.single j 1)
  rwa [Fintype.linearCombination_apply_single, one_smul, LinearMap.zero_apply, map_eq_zero] at this
