/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LHom.InverseTranspose
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Basic
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Contragredient

/-!
# The contragredient as a weak lift

This file proves that functoriality along the L-homomorphism `(t, w) ↦ (ᵗt⁻¹, w)` from the L-group
of `GL_n` to itself (`TauCeti.Langlands.LHom.inverseTranspose`) is the passage to the
contragredient. Let `π` be a representation of `GL_n(𝔸ᶠ)`. Then the twist `g ↦ π(ᵗg⁻¹)`, and the
smooth dual of `π` if `π` is smooth, are weak lifts of `π` along this L-homomorphism exactly if `π`
has Satake parameters at almost all places. No irreducibility is needed.

It follows that weak lifts can be dualized on either side. For example, if `P` is a weak lift of `π`
along `φ`, then the smooth dual of `P` is a weak lift of the smooth dual of `π` along the
L-homomorphism `(t, w) ↦ ᵗφ(ᵗt⁻¹, w)⁻¹`.

## Main results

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
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

namespace TauCeti.Langlands.LHom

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
  simp [isWeakLift_iff]

/-- **Dualizing the target of a weak lift, for the smooth dual**: the smooth dual of `P` is a weak
lift of `π` along `(t, w) ↦ ᵗφ(t, w)⁻¹` exactly if `P` is a weak lift of `π` along `φ`. -/
@[simp]
theorem isWeakLift_inverseTranspose_comp_smoothDual_iff [P.IsSmooth] :
    ((inverseTranspose ℂ W m).comp φ).IsWeakLift (V' := P.dual.smoothVectors.toSubmodule) Φ π
        P.smoothDual ↔ φ.IsWeakLift Φ π P := by
  simp [isWeakLift_iff]

/-- **Dualizing the source of a weak lift**: `P` is a weak lift of `g ↦ π(ᵗg⁻¹)` along
`(t, w) ↦ φ(ᵗt⁻¹, w)` exactly if it is a weak lift of `π` along `φ`. -/
@[simp]
theorem isWeakLift_comp_inverseTranspose_iff :
    (φ.comp (inverseTranspose ℂ W n)).IsWeakLift Φ
        (π.comp ↑(GeneralLinearGroup.inverseTranspose (n := Fin n) (A := FiniteAdeleRing O F))) P ↔
      φ.IsWeakLift Φ π P := by
  simp only [isWeakLift_iff, generalLinearHom_comp_apply, generalLinearHom_inverseTranspose_apply,
    Representation.hasSatakeParameterAt_comp_inverseTranspose_iff]
  exact eventually_congr <| .of_forall fun v ↦
    ⟨fun ⟨_, h⟩ ↦ ⟨_, h⟩, fun ⟨t, h⟩ ↦ ⟨GeneralLinearGroup.inverseTranspose t, by simpa using h⟩⟩

/-- **Dualizing the source of a weak lift, for the smooth dual**: `P` is a weak lift of the smooth
dual of `π` along `(t, w) ↦ φ(ᵗt⁻¹, w)` exactly if it is a weak lift of `π` along `φ`. -/
@[simp]
theorem isWeakLift_comp_inverseTranspose_smoothDual_iff [π.IsSmooth] :
    (φ.comp (inverseTranspose ℂ W n)).IsWeakLift (V := π.dual.smoothVectors.toSubmodule) Φ
        π.smoothDual P ↔ φ.IsWeakLift Φ π P := by
  simp only [isWeakLift_iff, generalLinearHom_comp_apply, generalLinearHom_inverseTranspose_apply,
    Representation.hasSatakeParameterAt_smoothDual_iff]
  exact eventually_congr <| .of_forall fun v ↦
    ⟨fun ⟨_, h⟩ ↦ ⟨_, h⟩, fun ⟨t, h⟩ ↦ ⟨GeneralLinearGroup.inverseTranspose t, by simpa using h⟩⟩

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
