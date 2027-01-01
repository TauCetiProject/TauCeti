/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.Length.Localization
import TauCeti.RingTheory.Length.Support

/-!
# The local multiplicity of an ideal at a prime

For an ideal `I` of a commutative ring `A` and a prime `p` of `A`, the length of `A_p ⧸ I A_p` over
the local ring `A_p` measures the subscheme `V(I)` of `Spec A` near `p`. It is zero exactly when
`p` does not lie on `V(I)`, and if `A ⧸ I` is Noetherian it is finite and nonzero exactly when `p`
is the generic point of an irreducible component of `V(I)`. For a closed point `p` this is the
multiplicity of an isolated point of `V(I)`; for a minimal prime `p` of `I` it is the multiplicity
of the component `V(p)` in `V(I)`.

## Main definitions

* `Ideal.localMultiplicity I p`: the length of `A_p ⧸ I A_p`, in `ℕ∞`.

## Main results

* `Ideal.localMultiplicity_eq_length_localizedModule`: the multiplicity is the length of the
  localization at `p` of the `A`-module `A ⧸ I`.
* `Ideal.localMultiplicity_eq_zero_iff`: the multiplicity vanishes exactly off `V(I)`.
* `Ideal.localMultiplicity_ne_top_iff`: if `A ⧸ I` is Noetherian, at a prime `p ⊇ I` the
  multiplicity is finite if and only if `p` is minimal over `I`.
* `Ideal.localMultiplicity_map_of_surjective`: for a surjection `f : A →+* B`, the multiplicity of
  `I B` at a prime of `B` is the multiplicity of `I + ker f` at its preimage in `A`.
-/

public section

namespace Ideal

variable {A : Type*} [CommRing A]

/-- The **local multiplicity** of the ideal `I` at the prime `p`: the length, in `ℕ∞`, of
`A_p ⧸ I A_p` over the local ring `A_p`. -/
noncomputable def localMultiplicity (I : Ideal A) (p : PrimeSpectrum A) : ℕ∞ :=
  Module.length (Localization.AtPrime p.asIdeal)
    (Localization.AtPrime p.asIdeal ⧸ I.map (algebraMap A (Localization.AtPrime p.asIdeal)))

theorem localMultiplicity_def (I : Ideal A) (p : PrimeSpectrum A) :
    I.localMultiplicity p = Module.length (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⧸ I.map (algebraMap A (Localization.AtPrime p.asIdeal))) :=
  (rfl)

/-- The local multiplicity of `I` at `p` is the length of the localization at `p` of the `A`-module
`A ⧸ I`. -/
theorem localMultiplicity_eq_length_localizedModule (I : Ideal A) (p : PrimeSpectrum A) :
    I.localMultiplicity p = Module.length (Localization.AtPrime p.asIdeal)
      (LocalizedModule.AtPrime p.asIdeal (A ⧸ I)) := by
  rw [localMultiplicity_def, ← Ideal.localized'_eq_map _ p.asIdeal.primeCompl]
  exact IsLocalizedModule.length_eq_length_localizedModule p.asIdeal.primeCompl
    (Submodule.toLocalizedQuotient' (Localization.AtPrime p.asIdeal) p.asIdeal.primeCompl
      (Algebra.linearMap A (Localization.AtPrime p.asIdeal)) I)

variable {I : Ideal A} {p : PrimeSpectrum A}

/-- The local multiplicity vanishes exactly at the primes that do not contain the ideal. -/
@[simp]
theorem localMultiplicity_eq_zero_iff : I.localMultiplicity p = 0 ↔ ¬I ≤ p.asIdeal := by
  rw [localMultiplicity_def, Module.length_eq_zero_iff, Ideal.Quotient.subsingleton_iff]
  refine ⟨fun htop hle ↦ ?_, IsLocalization.AtPrime.map_eq_top_of_not_le _⟩
  have := Ideal.map_mono (f := algebraMap A (Localization.AtPrime p.asIdeal)) hle
  rw [Localization.AtPrime.map_eq_maximalIdeal, htop, top_le_iff] at this
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top this

/-- A prime containing `I` at which the local multiplicity of `I` is finite is minimal over `I`. -/
theorem mem_minimalPrimes_of_localMultiplicity_ne_top (hIp : I ≤ p.asIdeal)
    (h : I.localMultiplicity p ≠ ⊤) : p.asIdeal ∈ I.minimalPrimes := by
  have : IsArtinianRing (Localization.AtPrime p.asIdeal ⧸
      I.map (algebraMap A (Localization.AtPrime p.asIdeal))) :=
    isArtinian_of_tower (Localization.AtPrime p.asIdeal)
      (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp h)).2
  have hle : I.map (algebraMap A (Localization.AtPrime p.asIdeal)) ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal) :=
    (Ideal.map_mono hIp).trans_eq Localization.AtPrime.map_eq_maximalIdeal
  have := mem_minimalPrimes_of_krullDimLE_zero_quotient hle
  rwa [IsLocalization.minimalPrimes_map p.asIdeal.primeCompl, Set.mem_preimage,
    Localization.AtPrime.under_maximalIdeal] at this

/-- Along a surjection `f : A →+* B`, the local multiplicity of `I B` at a prime `q` of `B` is the
local multiplicity of `I + ker f` at the preimage of `q`. -/
theorem localMultiplicity_map_of_surjective {B : Type*} [CommRing B] {f : A →+* B}
    (hf : Function.Surjective f) (I : Ideal A) (q : PrimeSpectrum B) :
    (I.map f).localMultiplicity q = (I ⊔ RingHom.ker f).localMultiplicity (q.comap f) := by
  let _ := f.toAlgebra
  -- `I + ker f` is the preimage of `I B`, so `A ⧸ (I + ker f)` is `B ⧸ I B` as an `A`-module
  have hcomap : I ⊔ RingHom.ker f =
      ((I.map f).restrictScalars A).comap (Algebra.linearMap A B) := by
    ext a
    rw [← comap_map_of_surjective' f hf, mem_comap, Submodule.mem_comap,
      Submodule.restrictScalars_mem, Algebra.linearMap_apply, RingHom.algebraMap_toAlgebra]
  have hrange : LinearMap.range (Algebra.linearMap A B) = ⊤ :=
    LinearMap.range_eq_top_of_surjective _ hf
  let e : (A ⧸ I ⊔ RingHom.ker f) ≃ₗ[A] B ⧸ I.map f :=
    (Submodule.quotEquivOfEq _ _ hcomap).trans <|
      ((Algebra.linearMap A B).quotientComapEquivOfSupEqTop _ (by rw [hrange, top_sup_eq])).trans
        (Submodule.Quotient.restrictScalarsEquiv A (I.map f))
  have hq : q.comap f = ⟨q.asIdeal.under A, inferInstance⟩ := PrimeSpectrum.ext <| by
    simp only [PrimeSpectrum.comap_asIdeal, under_def, RingHom.algebraMap_toAlgebra]
  rw [hq, localMultiplicity_eq_length_localizedModule, localMultiplicity_eq_length_localizedModule,
    ← Module.length_localizedModule_under_of_surjective (B ⧸ I.map f) hf q.asIdeal]
  exact IsLocalizedModule.length_eq_length_localizedModule (q.asIdeal.under A).primeCompl
    (LocalizedModule.mkLinearMap (q.asIdeal.under A).primeCompl (B ⧸ I.map f) ∘ₗ e.toLinearMap)

/-- If `A ⧸ I` is Noetherian, the local multiplicity of `I` is finite at the minimal primes of
`I`. -/
theorem localMultiplicity_ne_top_of_mem_minimalPrimes [IsNoetherianRing (A ⧸ I)]
    (h : p.asIdeal ∈ I.minimalPrimes) : I.localMultiplicity p ≠ ⊤ := by
  -- `p` is the preimage of a minimal prime `q` of `A ⧸ I`, at which the zero ideal has the same
  -- multiplicity
  rw [Ideal.minimalPrimes_eq_comap] at h
  obtain ⟨q, hq, hqp⟩ := h
  obtain rfl : PrimeSpectrum.comap (Ideal.Quotient.mk I) ⟨q, hq.1.1⟩ = p := PrimeSpectrum.ext hqp
  have key := localMultiplicity_map_of_surjective Ideal.Quotient.mk_surjective I ⟨q, hq.1.1⟩
  rw [Ideal.mk_ker, sup_idem, Ideal.map_quotient_self] at key
  have hfin := Module.isFiniteLength_localizedModule_of_mem_minimalPrimes
    (M := (A ⧸ I) ⧸ (⊥ : Ideal (A ⧸ I))) (by rwa [Ideal.annihilator_quotient])
  rwa [← key, localMultiplicity_eq_length_localizedModule, Module.length_ne_top_iff]

/-- If `A ⧸ I` is Noetherian, the local multiplicity of `I` at a prime containing `I` is finite if
and only if the prime is minimal over `I`. -/
theorem localMultiplicity_ne_top_iff [IsNoetherianRing (A ⧸ I)] (hIp : I ≤ p.asIdeal) :
    I.localMultiplicity p ≠ ⊤ ↔ p.asIdeal ∈ I.minimalPrimes :=
  ⟨mem_minimalPrimes_of_localMultiplicity_ne_top hIp, localMultiplicity_ne_top_of_mem_minimalPrimes⟩

/-- If `A ⧸ I` is Noetherian, a minimal prime of `I` has positive multiplicity as a natural
number. -/
theorem toNat_localMultiplicity_pos [IsNoetherianRing (A ⧸ I)]
    (h : p.asIdeal ∈ I.minimalPrimes) : 0 < (I.localMultiplicity p).toNat := by
  rw [pos_iff_ne_zero, Ne, ENat.toNat_eq_zero, not_or]
  exact ⟨by simpa using h.1.2, localMultiplicity_ne_top_of_mem_minimalPrimes h⟩

end Ideal
