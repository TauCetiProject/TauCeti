/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
import TauCeti.RingTheory.Artinian.Quotient
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Localization
import TauCeti.RingTheory.Length.Support

/-!
# The local multiplicity of an ideal at a prime

For an ideal `I` of a commutative ring `A` and a prime `p` of `A`, the length of `A_p ⧸ I A_p` over
the local ring `A_p` measures the subscheme `V(I)` of `Spec A` near `p`. It is zero exactly when
`p` does not lie on `V(I)`, and over a Noetherian ring it is finite and nonzero exactly when `p` is
the generic point of an irreducible component of `V(I)`. For a closed point `p` this is the
multiplicity of an isolated point of `V(I)`; for a minimal prime `p` of `I` it is the multiplicity
of the component `V(p)` in `V(I)`.

## Main definitions

* `Ideal.localMultiplicity I p`: the length of `A_p ⧸ I A_p`, in `ℕ∞`.

## Main results

* `Ideal.localMultiplicity_eq_zero_iff`: the multiplicity vanishes exactly off `V(I)`.
* `Ideal.localMultiplicity_ne_top_iff`: over a Noetherian ring and at a prime `p ⊇ I`, the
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
  have := mem_minimalPrimes_of_isArtinianRing_quotient hle
  rwa [IsLocalization.minimalPrimes_map p.asIdeal.primeCompl, Set.mem_preimage,
    Localization.AtPrime.under_maximalIdeal] at this

/-- Over a Noetherian ring, the local multiplicity of `I` is finite at the minimal primes of `I`. -/
theorem localMultiplicity_ne_top_of_mem_minimalPrimes [IsNoetherianRing A]
    (h : p.asIdeal ∈ I.minimalPrimes) : I.localMultiplicity p ≠ ⊤ := by
  have hfin := Module.isFiniteLength_localizedModule_of_mem_minimalPrimes
    (M := A ⧸ I) (by rwa [Ideal.annihilator_quotient])
  have key := IsLocalizedModule.length_eq_length_localizedModule
    (S := Localization.AtPrime p.asIdeal) p.asIdeal.primeCompl
    (Submodule.toLocalizedQuotient' (Localization.AtPrime p.asIdeal) p.asIdeal.primeCompl
      (Algebra.linearMap A (Localization.AtPrime p.asIdeal)) I)
  rw [localMultiplicity_def, ← Ideal.localized'_eq_map _ p.asIdeal.primeCompl, key,
    Module.length_ne_top_iff]
  exact hfin

/-- Over a Noetherian ring and at a prime containing `I`, the local multiplicity of `I` is finite
if and only if the prime is minimal over `I`. -/
theorem localMultiplicity_ne_top_iff [IsNoetherianRing A] (hIp : I ≤ p.asIdeal) :
    I.localMultiplicity p ≠ ⊤ ↔ p.asIdeal ∈ I.minimalPrimes :=
  ⟨mem_minimalPrimes_of_localMultiplicity_ne_top hIp, localMultiplicity_ne_top_of_mem_minimalPrimes⟩

/-- Over a Noetherian ring, a minimal prime of `I` has positive multiplicity as a natural number. -/
theorem toNat_localMultiplicity_pos [IsNoetherianRing A] (h : p.asIdeal ∈ I.minimalPrimes) :
    0 < (I.localMultiplicity p).toNat := by
  rw [pos_iff_ne_zero, Ne, ENat.toNat_eq_zero, not_or]
  exact ⟨by simpa using h.1.2, localMultiplicity_ne_top_of_mem_minimalPrimes h⟩

/-- Along a surjection `f : A →+* B`, the local multiplicity of `I B` at a prime `q` of `B` is the
local multiplicity of `I + ker f` at the preimage of `q`. -/
theorem localMultiplicity_map_of_surjective {B : Type*} [CommRing B] {f : A →+* B}
    (hf : Function.Surjective f) (I : Ideal A) (q : PrimeSpectrum B) :
    (I.map f).localMultiplicity q = (I ⊔ RingHom.ker f).localMultiplicity (q.comap f) := by
  have hq : (q.comap f).asIdeal = q.asIdeal.comap f := PrimeSpectrum.comap_asIdeal f q
  let φ := Localization.localRingHom (q.comap f).asIdeal q.asIdeal f hq
  have hφ : Function.Surjective φ :=
    (RingHom.surjectiveOnStalks_of_surjective hf).localRingHom_surjective _ _ _
  have hker : RingHom.ker φ =
      (RingHom.ker f).map (algebraMap A (Localization.AtPrime (q.comap f).asIdeal)) := by
    have hcompl : (q.comap f).asIdeal.primeCompl.map f = q.asIdeal.primeCompl := by
      simpa only [hq] using map_primeCompl_comap_of_surjective f hf q.asIdeal
    simp only [φ, Localization.localRingHom]
    exact IsLocalization.ker_map (Localization.AtPrime q.asIdeal) f hcompl
  have hmap : (I.map f).map (algebraMap B (Localization.AtPrime q.asIdeal)) =
      (I.map (algebraMap A (Localization.AtPrime (q.comap f).asIdeal))).map φ := by
    rw [map_map, map_map]
    congr 1
    ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, Localization.localRingHom_to_map]
  have h := length_quotient_map_of_surjective
    (I.map (algebraMap A (Localization.AtPrime (q.comap f).asIdeal))) hφ
  -- the length lemma is stated for any type of ring homomorphisms, so `φ` appears coerced in `h`
  rw [show RingHomClass.toRingHom φ = φ from RingHom.ext fun _ ↦ by rw [RingHom.coe_coe]] at h
  rw [localMultiplicity_def, localMultiplicity_def, hmap, h, hker, Ideal.map_sup]

end Ideal
