/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import TauCeti.RepresentationTheory.Langlands.CharacterSatake
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev

/-!
# Recovery of finite-order character blocks at almost all primes

For characters factoring through a common finite Galois group, Chebotarev supplies a
prime outside any finite exceptional set for each conjugacy class. The residue cardinality
at that prime separates the radii of the different twists.
-/

public section

namespace TauCeti.Langlands

open NumberField.Chebotarev IsDedekindDomain Filter
open scoped _root_.NumberField

/-- A multiset of finite-order character blocks is determined by the spectra at almost
all unramified primes. At each prime we evaluate on representatives of its Frobenius
class, which give the same values since the characters take values in the circle. -/
theorem eq_of_eventually_characterSatake_eq
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] {s t : Multiset ((Gal(L/K) →* Circle) × ℕ)}
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∀ σ : Gal(L/K), v ∈ frobeniusPrimeSet K L (ConjClasses.mk σ) →
        characterSatake σ (Real.sqrt (Ideal.absNorm v.asIdeal)) s =
          characterSatake σ (Real.sqrt (Ideal.absNorm v.asIdeal)) t) :
    s = t := by
  apply eq_of_characterSatake_eq
  intro σ
  obtain ⟨v, hv, he⟩ :=
    ((infinite_frobeniusPrimeSet K L (ConjClasses.mk σ)).frequently_cofinite.and_eventually h).exists
  have hq : 1 < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast Ideal.one_lt_absNorm v.ne_bot v.isPrime.ne_top
  have hr : 1 < ‖(Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_lt_sqrt zero_le_one hq
  exact ⟨_, norm_pos_iff.mp (zero_lt_one.trans hr), hr.ne', he σ hv⟩

end TauCeti.Langlands
