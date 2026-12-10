/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.RingTheory.Ideal.Operations.Pi

/-!
# Coordinatewise reduction to the residue field

Reduction on a product of copies of a local ring `R` is a surjective semilinear map
`IsLocalRing.residuePi R ι : (ι → R) →ₛₗ[residue R] (ι → ResidueField R)`
(`residuePi_surjective`). For a finite product its kernel is `𝔪 • ⊤` (`ker_residuePi`), so inverse
images under reduction identify residue subspaces with the submodules containing `𝔪 • ⊤`.

## Provenance

* sqrt-of-2, [Tau Ceti PR #51046](https://github.com/TauCetiProject/TauCeti/pull/51046):
  earlier formalization of this map, whose approach is followed here.
-/

public section

open scoped Matrix Pointwise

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

/-- The inverse image of any residue submodule contains the maximal ideal multiple, even
for an infinite product. -/
theorem maximalIdeal_smul_top_le_comap_residuePi
    (P : Submodule (ResidueField R) (ι → ResidueField R)) :
    maximalIdeal R • ⊤ ≤ P.comap (residuePi R ι) := by
  refine Submodule.smul_le.mpr fun a ha x _ ↦ ?_
  rw [Submodule.mem_comap, map_smulₛₗ, (residue_eq_zero_iff a).mpr ha, zero_smul]
  exact P.zero_mem

/-- Coordinatewise reduction commutes with multiplication of a vector by a matrix. -/
@[simp]
theorem residuePi_mulVec {κ : Type*} [Fintype ι] (A : Matrix κ ι R) (v : ι → R) :
    residuePi R κ (A *ᵥ v) = A.map (residue R) *ᵥ residuePi R ι v := by
  funext i
  simpa only [residuePi_apply, coe_residuePi] using RingHom.map_mulVec (residue R) A v i

end IsLocalRing

namespace Matrix.GeneralLinearGroup

open IsLocalRing

/-- The pullback of a residue submodule translated by the reduction of `g` is the translate
of its pullback by `g`, with both actions given by multiplication on column vectors. -/
theorem comap_residuePi_map_mulVecLin {R ι : Type*} [CommRing R] [IsLocalRing R]
    [Fintype ι] [DecidableEq ι] (g : GL ι R) (P : Submodule (ResidueField R) (ι → ResidueField R)) :
    (P.map (g.val.map (residue R)).mulVecLin).comap (residuePi R ι) =
      (P.comap (residuePi R ι)).map g.val.mulVecLin := by
  refine le_antisymm ?_ ?_
  · intro v hv
    obtain ⟨y, hy, h⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hv)
    have hred : residuePi R ι (g⁻¹.val *ᵥ v) = y := by
      rw [residuePi_mulVec, ← h, Matrix.mulVecLin_apply]
      simp only [Matrix.coe_units_inv, Matrix.mulVec_mulVec, coe_map_inv_mul_map, Matrix.one_mulVec]
    refine Submodule.mem_map.mpr ⟨g⁻¹.val *ᵥ v, ?_, ?_⟩
    · rwa [Submodule.mem_comap, hred]
    · simp [Matrix.mulVec_mulVec]
  · rintro _ ⟨v, hv, rfl⟩
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, residuePi_mulVec]
    exact Submodule.mem_map_of_mem hv

end Matrix.GeneralLinearGroup
