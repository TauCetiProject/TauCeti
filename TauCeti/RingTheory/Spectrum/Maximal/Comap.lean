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

If `f : R →+* S` is a surjective homomorphism of commutative rings whose kernel is contained in the
Jacobson radical of `R`, then `f.ker` lies in every maximal ideal of `R`
(`RingHom.ker_le_of_isMaximal`), and pullback/pushforward of ideals yields a bijection
`MaximalSpectrum S ≃ MaximalSpectrum R` (`RingHom.maximalSpectrumComapEquiv`).
-/

public section

namespace RingHom

/-- If the kernel of `f : R →+* S` lies in the Jacobson radical of `R`, then it lies in every
maximal ideal of `R`. -/
theorem ker_le_of_isMaximal {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hker : RingHom.ker f ≤ Ideal.jacobson (⊥ : Ideal R)) (I : Ideal R) [I.IsMaximal] :
    RingHom.ker f ≤ I :=
  hker.trans (by rw [Ideal.jacobson_bot]; exact Ring.jacobson_le_of_isMaximal I)

/-- A surjective homomorphism of commutative rings whose kernel lies in the Jacobson radical
induces a bijection between maximal spectra via pullback and pushforward of ideals. -/
noncomputable def maximalSpectrumComapEquiv {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    (hker : RingHom.ker f ≤ Ideal.jacobson (⊥ : Ideal R)) :
    MaximalSpectrum S ≃ MaximalSpectrum R where
  toFun m := ⟨m.asIdeal.comap f, Ideal.comap_isMaximal_of_surjective _ hf⟩
  invFun M := ⟨M.asIdeal.map f,
    Ideal.IsMaximal.map_of_surjective_of_ker_le hf (ker_le_of_isMaximal hker M.asIdeal)⟩
  left_inv m := MaximalSpectrum.ext <| Ideal.map_comap_of_surjective _ hf m.asIdeal
  right_inv M := MaximalSpectrum.ext <| by
    dsimp only
    rw [Ideal.comap_map_of_surjective _ hf, ← RingHom.ker_eq_comap_bot,
      sup_of_le_left (ker_le_of_isMaximal hker M.asIdeal)]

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
