/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InverseTranspose
public import TauCeti.RepresentationTheory.Langlands.LHom.Admissible
public import TauCeti.RepresentationTheory.Langlands.LHom.GeneralLinear

/-!
# The inverse transpose as an L-homomorphism

The inverse transpose `t ↦ ᵗt⁻¹` is an automorphism of the algebraic group `GL_n`. It defines an
L-homomorphism `(t, w) ↦ (ᵗt⁻¹, w)` from the L-group of `GL_n` to itself, which is an involution.
Functoriality along it is the passage to the contragredient
(`TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Contragredient`).

## Main definitions

* `TauCeti.Langlands.LHom.inverseTranspose`: the L-homomorphism `(t, w) ↦ (ᵗt⁻¹, w)`.

## Main results

* `TauCeti.Langlands.LHom.generalLinearHom_inverseTranspose_apply`: its matrix part.
* `TauCeti.Langlands.LHom.inverseTranspose_comp_self`: it is an involution.
* `TauCeti.Langlands.LHom.determinantZPow_comp_inverseTranspose`,
  `TauCeti.Langlands.LHom.inverseTranspose_one`: it inverts the powers of the determinant, and for
  `n = 1` it is the inversion of `GL₁`.
* `TauCeti.Langlands.LHom.isAdmissible_inverseTranspose`: it is admissible.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
-/

public section

open CategoryTheory Matrix
open TauCeti.GeneralLinear (coordinateHopfAlgebra pointsMulEquiv)

namespace TauCeti.Langlands.LHom

section Definition

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E] {W : Type*} [Group W] [TopologicalSpace W]
  {n : ℕ}

variable (E W n) in
/-- **The L-homomorphism `(t, w) ↦ (ᵗt⁻¹, w)`** from the L-group of `GL_n` to itself. -/
noncomputable def inverseTranspose :
    LHom (1 : W →* Aut (coordinateHopfAlgebra E n)) (1 : W →* Aut (coordinateHopfAlgebra E n)) :=
  ofEquivariant (GeneralLinear.inverseTransposeCoordinateIso E n).hom (by simp)

@[simp]
theorem inverseTranspose_hom :
    (inverseTranspose E W n).hom = (GeneralLinear.inverseTransposeCoordinateIso E n).hom :=
  ofEquivariant_hom ..

@[simp]
theorem inverseTranspose_cocycle : (inverseTranspose E W n).cocycle = 1 :=
  ofEquivariant_cocycle ..

/-- The pull-back of `(t, w) ↦ (ᵗt⁻¹, w)` along `ι : W' → W` is the same L-homomorphism over
`W'`. -/
@[simp]
theorem inverseTranspose_comap {W' : Type*} [Group W'] [TopologicalSpace W'] (ι : W' →ₜ* W) :
    -- The trivial action of `W` pulls back to the trivial action of `W'` by definition.
    (inverseTranspose E W n).comap ι = inverseTranspose E W' n :=
  ofEquivariant_comap ..

/-- For `n = 1` the inverse transpose is the inversion of `GL₁`. -/
theorem inverseTranspose_one : inverseTranspose E W 1 = determinantZPow E W 1 (-1) := by
  refine LHom.ext (_root_.CommHopfAlgCat.hom_ext ?_) (by simp)
  rw [determinantZPow_hom, inverseTranspose_hom, _root_.CommHopfAlgCat.hom_ofHom,
    _root_.zpow_neg_one,
    ← GeneralLinear.mapGroupLike_inverseTransposeCoordinateIso_determinantGroupLike,
    ← GeneralLinear.comp_coordinateBialgHomOfGroupLike,
    GeneralLinear.coordinateBialgHomOfGroupLike_determinantGroupLike, BialgHom.comp_id]

variable [IsTopologicalRing E]

/-- The matrix part of the L-homomorphism `(t, w) ↦ (ᵗt⁻¹, w)` is `(t, w) ↦ ᵗt⁻¹`. -/
@[simp]
theorem generalLinearHom_inverseTranspose_apply (x : GL (Fin n) E × W) :
    (inverseTranspose E W n).generalLinearHom x = GeneralLinearGroup.inverseTranspose x.1 := by
  have h := GeneralLinear.pointsMulEquiv_toConv_comp_inverseTransposeCoordinateIso E
    ((pointsMulEquiv (R := E) n).symm x.1)
  rw [generalLinearHom_apply, inverseTranspose_hom, inverseTranspose_cocycle]
  simpa using h

/-- **The inverse transpose is an involution** of the L-group of `GL_n`. -/
@[simp]
theorem inverseTranspose_comp_self :
    (inverseTranspose E W n).comp (inverseTranspose E W n) =
      LHom.id (1 : W →* Aut (coordinateHopfAlgebra E n)) := by
  simp only [inverseTranspose, ofEquivariant_comp_ofEquivariant,
    GeneralLinear.inverseTransposeCoordinateIso_hom_comp_self]
  exact LHom.ext (by simp) (by simp)

/-- The inverse transpose, followed by `det ^ k`, is `det ^ (-k)`. -/
@[simp]
theorem determinantZPow_comp_inverseTranspose (k : ℤ) :
    (determinantZPow E W n k).comp (inverseTranspose E W n) = determinantZPow E W n (-k) := by
  refine LHom.ext (_root_.CommHopfAlgCat.hom_ext ?_) (CrossedCocycle.ext fun w ↦ by
    simp [-BialgHom.mapDomain_apply])
  rw [comp_hom, determinantZPow_hom, determinantZPow_hom, inverseTranspose_hom,
    _root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom,
    _root_.CommHopfAlgCat.hom_ofHom, GeneralLinear.comp_coordinateBialgHomOfGroupLike, map_zpow,
    GeneralLinear.mapGroupLike_inverseTransposeCoordinateIso_determinantGroupLike,
    _root_.inv_zpow']

end Definition

/-- The L-homomorphism `(t, w) ↦ (ᵗt⁻¹, w)` is admissible. -/
@[simp]
theorem isAdmissible_inverseTranspose {E : Type*} [Field E] [CharZero E] [TopologicalSpace E]
    [IsTopologicalRing E] {W : Type*} [Group W] [TopologicalSpace W] (n : ℕ) :
    (inverseTranspose E W n).IsAdmissible :=
  isAdmissible_ofEquivariant ..

end TauCeti.Langlands.LHom
