/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Spectrum.Maximal.Basic

/-!
# Maximal spectra under surjections with radical kernel

If `f : R →+* S` is a surjective homomorphism of commutative rings, pullback of ideals defines an
injective map `MaximalSpectrum S → MaximalSpectrum R` (`RingHom.maximalSpectrumComap`,
`RingHom.maximalSpectrumComap_injective`). If moreover its kernel is contained in the Jacobson
radical of `R`, then pullback/pushforward of ideals yields a bijection
`MaximalSpectrum S ≃ MaximalSpectrum R` (`RingHom.maximalSpectrumComapEquiv`).
-/

public section

namespace RingHom

/-- Pullback of a maximal ideal along a surjective homomorphism of commutative rings. -/
def maximalSpectrumComap {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (m : MaximalSpectrum S) : MaximalSpectrum R :=
  ⟨m.asIdeal.comap f, Ideal.comap_isMaximal_of_surjective f hf⟩

@[simp]
theorem maximalSpectrumComap_asIdeal {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (m : MaximalSpectrum S) :
    (f.maximalSpectrumComap hf m).asIdeal = m.asIdeal.comap f := by
  rw [maximalSpectrumComap]

/-- Pullback of maximal ideals along a surjective ring homomorphism is injective. -/
theorem maximalSpectrumComap_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) :
    Function.Injective (f.maximalSpectrumComap hf) :=
  fun _ _ h ↦ MaximalSpectrum.ext <|
    Ideal.comap_injective_of_surjective f hf (congrArg MaximalSpectrum.asIdeal h)

/-- A surjective homomorphism of commutative rings whose kernel lies in the Jacobson radical
induces a bijection between maximal spectra via pullback and pushforward of ideals. -/
noncomputable def maximalSpectrumComapEquiv {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    (hker : RingHom.ker f ≤ Ideal.jacobson (⊥ : Ideal R)) :
    MaximalSpectrum S ≃ MaximalSpectrum R where
  toFun := f.maximalSpectrumComap hf
  invFun M := ⟨M.asIdeal.map f,
    Ideal.IsMaximal.map_of_surjective_of_ker_le hf
      (hker.trans (Ideal.jacobson_bot (R := R) ▸ Ring.jacobson_le_of_isMaximal M.asIdeal))⟩
  left_inv m := MaximalSpectrum.ext <| Ideal.map_comap_of_surjective _ hf m.asIdeal
  right_inv M := MaximalSpectrum.ext <| by
    dsimp only
    rw [maximalSpectrumComap_asIdeal, Ideal.comap_map_of_surjective _ hf,
      ← RingHom.ker_eq_comap_bot, sup_of_le_left
        (hker.trans (Ideal.jacobson_bot (R := R) ▸ Ring.jacobson_le_of_isMaximal M.asIdeal))]

@[simp]
theorem maximalSpectrumComapEquiv_apply_asIdeal {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    (hker : RingHom.ker f ≤ Ideal.jacobson (⊥ : Ideal R)) (m : MaximalSpectrum S) :
    (f.maximalSpectrumComapEquiv hf hker m).asIdeal = m.asIdeal.comap f := by
  rw [maximalSpectrumComapEquiv]
  rfl

@[simp]
theorem maximalSpectrumComapEquiv_symm_apply_asIdeal {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    (hker : RingHom.ker f ≤ Ideal.jacobson (⊥ : Ideal R)) (M : MaximalSpectrum R) :
    ((f.maximalSpectrumComapEquiv hf hker).symm M).asIdeal = M.asIdeal.map f := by
  rw [maximalSpectrumComapEquiv]
  rfl

end RingHom
