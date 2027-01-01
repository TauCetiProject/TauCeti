/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InverseTranspose
public import TauCeti.RepresentationTheory.Langlands.LHom.Admissible
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Contragredient

/-!
# The contragredient as a weak lift

The inverse transpose `t ↦ ᵗt⁻¹` is an automorphism of the algebraic group `GL_n`. It defines an
L-homomorphism `(t, w) ↦ (ᵗt⁻¹, w)` from the L-group of `GL_n` to itself, which is an involution.
This file proves that functoriality along it is the passage to the contragredient. Let `π` be a
representation of `GL_n(𝔸ᶠ)`. Then the twist `g ↦ π(ᵗg⁻¹)`, and the smooth dual of `π` if `π` is
smooth, are weak lifts of `π` along this L-homomorphism exactly if `π` has Satake parameters at
almost all places. No irreducibility is needed.

It follows that weak lifts can be dualized on either side. For example, if `P` is a weak lift of `π`
along `φ`, then the smooth dual of `P` is a weak lift of the smooth dual of `π` along the
L-homomorphism `(t, w) ↦ ᵗφ(ᵗt⁻¹, w)⁻¹`.

## Main definitions

* `TauCeti.Langlands.LHom.inverseTranspose`: the L-homomorphism `(t, w) ↦ (ᵗt⁻¹, w)`.

## Main results

* `TauCeti.Langlands.LHom.generalLinearHom_inverseTranspose_apply`: its matrix part.
* `TauCeti.Langlands.LHom.inverseTranspose_comp_self`: it is an involution.
* `TauCeti.Langlands.LHom.determinantZPow_comp_inverseTranspose`,
  `TauCeti.Langlands.LHom.inverseTranspose_one`: it inverts the powers of the determinant, and for
  `n = 1` it is the inversion of `GL₁`.
* `TauCeti.Langlands.LHom.isWeakLift_inverseTranspose_iff`,
  `TauCeti.Langlands.LHom.isWeakLift_inverseTranspose_smoothDual_iff`: the contragredient is a weak
  lift.
* `TauCeti.Langlands.LHom.isWeakLift_inverseTranspose_comp_iff`,
  `TauCeti.Langlands.LHom.isWeakLift_comp_inverseTranspose_iff`, with versions for the smooth dual:
  dualizing the target or the source of a weak lift.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
-/

public section

open CategoryTheory Filter IsDedekindDomain Matrix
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

/-- For `n = 1` the inverse transpose is the inversion of `GL₁`. -/
theorem inverseTranspose_one : inverseTranspose E W 1 = determinantZPow E W 1 (-1) := by
  rw [← determinantZPow_comp_inverseTranspose, determinantZPow_one_one, id_comp]

end Definition

/-- The L-homomorphism `(t, w) ↦ (ᵗt⁻¹, w)` is admissible. -/
@[simp]
theorem isAdmissible_inverseTranspose {E : Type*} [Field E] [CharZero E] [TopologicalSpace E]
    [IsTopologicalRing E] {W : Type*} [Group W] [TopologicalSpace W] (n : ℕ) :
    (inverseTranspose E W n).IsAdmissible :=
  isAdmissible_ofEquivariant ..

/-! ### Weak lifts -/

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F]
  {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {m n : ℕ}
  {W : Type*} [Group W] [TopologicalSpace W]
  {φ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (1 : W →* Aut (coordinateHopfAlgebra ℂ m))}
  {Φ : HeightOneSpectrum O → Set W}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V'}

/-- **Dualizing the target of a weak lift**: `g ↦ P(ᵗg⁻¹)` is a weak lift of `π` along
`(t, w) ↦ ᵗφ(t, w)⁻¹` exactly if `P` is a weak lift of `π` along `φ`. -/
@[simp]
theorem isWeakLift_inverseTranspose_comp_iff :
    ((inverseTranspose ℂ W m).comp φ).IsWeakLift Φ π
        (P.comp ↑(GeneralLinearGroup.inverseTranspose (n := Fin m) (A := FiniteAdeleRing O F))) ↔
      φ.IsWeakLift Φ π P := by
  simp only [isWeakLift_iff, generalLinearHom_comp_apply, generalLinearHom_inverseTranspose_apply,
    Representation.hasSatakeParameterAt_comp_inverseTranspose_iff]

/-- **Dualizing the target of a weak lift, for the smooth dual**: the smooth dual of `P` is a weak
lift of `π` along `(t, w) ↦ ᵗφ(t, w)⁻¹` exactly if `P` is a weak lift of `π` along `φ`. -/
@[simp]
theorem isWeakLift_inverseTranspose_comp_smoothDual_iff [P.IsSmooth] :
    ((inverseTranspose ℂ W m).comp φ).IsWeakLift (V' := P.dual.smoothVectors.toSubmodule) Φ π
        P.smoothDual ↔ φ.IsWeakLift Φ π P := by
  simp only [isWeakLift_iff, generalLinearHom_comp_apply, generalLinearHom_inverseTranspose_apply,
    Representation.hasSatakeParameterAt_smoothDual_iff]

/-- **Dualizing the source of a weak lift**: `P` is a weak lift of `g ↦ π(ᵗg⁻¹)` along
`(t, w) ↦ φ(ᵗt⁻¹, w)` exactly if it is a weak lift of `π` along `φ`. -/
@[simp]
theorem isWeakLift_comp_inverseTranspose_iff :
    (φ.comp (inverseTranspose ℂ W n)).IsWeakLift Φ
        (π.comp ↑(GeneralLinearGroup.inverseTranspose (n := Fin n) (A := FiniteAdeleRing O F))) P ↔
      φ.IsWeakLift Φ π P := by
  simp only [isWeakLift_iff, generalLinearHom_comp_apply, generalLinearHom_inverseTranspose_apply]
  refine eventually_congr <| .of_forall fun v ↦ ?_
  rw [GeneralLinearGroup.inverseTranspose.surjective.exists]
  simp only [Representation.hasSatakeParameterAt_comp_inverseTranspose_iff,
    GeneralLinearGroup.inverseTranspose_inverseTranspose]

/-- **Dualizing the source of a weak lift, for the smooth dual**: `P` is a weak lift of the smooth
dual of `π` along `(t, w) ↦ φ(ᵗt⁻¹, w)` exactly if it is a weak lift of `π` along `φ`. -/
@[simp]
theorem isWeakLift_comp_inverseTranspose_smoothDual_iff [π.IsSmooth] :
    (φ.comp (inverseTranspose ℂ W n)).IsWeakLift (V := π.dual.smoothVectors.toSubmodule) Φ
        π.smoothDual P ↔ φ.IsWeakLift Φ π P := by
  simp only [isWeakLift_iff, generalLinearHom_comp_apply, generalLinearHom_inverseTranspose_apply]
  refine eventually_congr <| .of_forall fun v ↦ ?_
  rw [GeneralLinearGroup.inverseTranspose.surjective.exists]
  simp

/-- **The twist by the inverse transpose is a weak lift**: `g ↦ π(ᵗg⁻¹)` is a weak lift of `π` along
`(t, w) ↦ (ᵗt⁻¹, w)` exactly if `π` has Satake parameters at almost all places. -/
@[simp]
theorem isWeakLift_inverseTranspose_iff :
    (inverseTranspose ℂ W n).IsWeakLift Φ π
        (π.comp ↑(GeneralLinearGroup.inverseTranspose (n := Fin n) (A := FiniteAdeleRing O F))) ↔
      ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t := by
  rw [← isWeakLift_id_iff (W := W) (Φ := Φ), ← isWeakLift_inverseTranspose_comp_iff
    (φ := LHom.id (1 : W →* Aut (coordinateHopfAlgebra ℂ n))), comp_id]

/-- **The smooth dual is a weak lift**: the smooth dual of a smooth representation `π` is a weak
lift of `π` along `(t, w) ↦ (ᵗt⁻¹, w)` exactly if `π` has Satake parameters at almost all places. -/
@[simp]
theorem isWeakLift_inverseTranspose_smoothDual_iff [π.IsSmooth] :
    (inverseTranspose ℂ W n).IsWeakLift (V' := π.dual.smoothVectors.toSubmodule) Φ π
        π.smoothDual ↔
      ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t := by
  rw [← isWeakLift_id_iff (W := W) (Φ := Φ), ← isWeakLift_inverseTranspose_comp_smoothDual_iff
    (φ := LHom.id (1 : W →* Aut (coordinateHopfAlgebra ℂ n))), comp_id]

end TauCeti.Langlands.LHom
