/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Multiplicities of ideals in a completed integer ring

Extending an ideal of a Dedekind domain to the integer ring of its completion preserves its
multiplicity at the selected prime. The prime generates the maximal ideal of the completion,
so its ramification index in this extension is one. This comparison lets coefficients of
global ideals be read in the completed ring.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.multiplicity_map_adicCompletionIntegers`: the multiplicity
  of `v` in a nonzero ideal `N` is that of the maximal ideal `𝔭_v` in the extension `N𝒪_v`.
* `IsDedekindDomain.HeightOneSpectrum.map_adicCompletionIntegers_eq_maximalIdeal_pow`: for
  `N ≠ ⊥`, the ideal `N𝒪_v` is `𝔭_vᵉ`, where `e` is the exponent of `v` in `N`.
* `IsDedekindDomain.HeightOneSpectrum.map_adicCompletionIntegers_eq_top_iff`: `N𝒪_v` is `𝒪_v`
  exactly when `v ∤ N`.
-/

public section
noncomputable section

open IsDedekindDomain IsLocalRing

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The coefficient at `v` of a nonzero ideal equals the coefficient at the maximal ideal after
extension to the integer ring of the `v`-adic completion. -/
@[simp]
theorem multiplicity_map_adicCompletionIntegers (v : HeightOneSpectrum R)
    (I : Ideal R) (_hI : I ≠ ⊥) :
    multiplicity (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
        (I.map (algebraMap R (v.adicCompletionIntegers K))) =
      multiplicity v.asIdeal I := by
  let B := v.adicCompletionIntegers K
  let P : Ideal B := IsLocalRing.maximalIdeal B
  have hmap : Ideal.map (algebraMap R B) v.asIdeal = P :=
    v.map_asIdeal_adicCompletionIntegers (K := K)
  have hP : P ≠ ⊥ := IsDiscreteValuationRing.not_a_field B
  have hPprime : P.IsPrime := inferInstance
  have : P.LiesOver v.asIdeal :=
    (Ideal.liesOver_iff_dvd_map hPprime.ne_top).2
      (by rw [hmap])
  have hP' : Prime P := Ideal.prime_of_isPrime hP hPprime
  have hidx : P.ramificationIdx R = 1 := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity v.asIdeal P
      (by rw [hmap]; exact hP), hmap]
    exact multiplicity_self (FiniteMultiplicity.of_prime_left hP' hP)
  rw [Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul v.asIdeal P hP I, hidx,
    one_mul]

variable (K) in
/-- **The extension of a nonzero ideal to `𝒪_v` is a power of the maximal ideal**:
`N𝒪_v = 𝔭_vᵉ`, where `e` is the exponent of `v` in the factorization of `N`. -/
theorem map_adicCompletionIntegers_eq_maximalIdeal_pow (v : HeightOneSpectrum R) {N : Ideal R}
    (hN : N ≠ ⊥) :
    N.map (algebraMap R (v.adicCompletionIntegers K)) =
      maximalIdeal (v.adicCompletionIntegers K) ^ multiplicity v.asIdeal N := by
  have hN' : N.map (algebraMap R (v.adicCompletionIntegers K)) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective R (v.adicCompletionIntegers K))).not.2 hN
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal (v.adicCompletionIntegers K)
    (IsPrincipalIdealRing.principal _) _ hN'
  rw [← v.multiplicity_map_adicCompletionIntegers (K := K) N hN, hn,
    multiplicity_pow_self (IsDiscreteValuationRing.not_a_field _)
      (Ideal.isUnit_iff.not.2 (maximalIdeal.isMaximal _).ne_top)]

variable (K) in
/-- The extension `N𝒪_v` of `N` to `𝒪_v` is the whole of `𝒪_v` exactly when `v` does not divide
`N`. -/
theorem map_adicCompletionIntegers_eq_top_iff (v : HeightOneSpectrum R) {N : Ideal R} :
    N.map (algebraMap R (v.adicCompletionIntegers K)) = ⊤ ↔ ¬ N ≤ v.asIdeal := by
  rw [← v.under_maximalIdeal_adicCompletionIntegers (K := K), Ideal.under_def,
    ← Ideal.map_le_iff_le_comap]
  exact ⟨fun h ↦ by simpa [h] using (maximalIdeal.isMaximal _).ne_top,
    fun h ↦ by_contra fun h' ↦ h (le_maximalIdeal h')⟩

variable (K) in
/-- The extension `N𝒪_v` of a squarefree ideal `N` divisible by `v` is the maximal ideal of
`𝒪_v`. -/
theorem map_adicCompletionIntegers_eq_maximalIdeal_of_squarefree (v : HeightOneSpectrum R)
    {N : Ideal R} (hN : Squarefree N) (h : N ≤ v.asIdeal) :
    N.map (algebraMap R (v.adicCompletionIntegers K)) =
      maximalIdeal (v.adicCompletionIntegers K) := by
  obtain ⟨J, rfl⟩ := Ideal.dvd_iff_le.2 h
  have hJ : ¬J ≤ v.asIdeal := fun hle ↦ by
    obtain ⟨J', rfl⟩ := Ideal.dvd_iff_le.2 hle
    exact v.prime.not_isUnit (hN _ ⟨J', by rw [mul_assoc]⟩)
  rw [Ideal.map_mul, v.map_asIdeal_adicCompletionIntegers,
    (v.map_adicCompletionIntegers_eq_top_iff K).2 hJ, Ideal.mul_top]

end IsDedekindDomain.HeightOneSpectrum

end
