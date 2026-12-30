/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.Reduction
public import Mathlib.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Ideal.IntegralClosure.LinearBound

/-!
# Integral closures of ideals and adic completion

Let `J` be a finitely generated ideal of a commutative ring `R`, let `R̂` be the `J`-adic
completion, and let `I` be an ideal with `J ≤ √I`, so that `I` contains a power of `J`. Then `R` and
`R̂` have the same quotients by the powers of `I`, and integral closure commutes with completion:
`(I R̂)‾ = I‾ R̂`. In particular this holds for the completion of a Noetherian local ring at its
maximal ideal and every ideal that is primary to it. No flatness or Noetherian hypothesis is needed.
Since ideals of `R` containing a power of `J` are contracted from `R̂`, inclusions and equalities
between the integral closures of the powers of `I`, products of these with powers of `I`, and powers
of `I` can be checked after completion.

For an arbitrary ideal `I` of a Noetherian local ring, `(I R̂)‾` can be larger than `I‾ R̂`, for
instance for `I = 0` if `R` is reduced and `R̂` is not. But `R → R̂` is faithfully flat, so linear
bounds `(I ^ (n + k))‾ ≤ I ^ n` descend from `R̂` to `R`. If `R̂` is reduced, they can moreover be
tested in the complete local domains `R̂ ⧸ P`, for `P` a minimal prime of `R̂`. This reduces Rees's
theorem, that such bounds exist for every ideal of a Noetherian local ring with reduced completion,
to complete local domains. The reduction works for the completion of any Noetherian ring along an
ideal in its Jacobson radical.

## Main results

* `Ideal.integralClosure_map_adicCompletion`, `Ideal.integralClosure_map_adicCompletion_pow`:
  `(I R̂)‾ = I‾ R̂` and `((I R̂) ^ n)‾ = (I ^ n)‾ R̂` if `J ≤ √I`.
* `Ideal.integralClosure_map_adicCompletion_eq_self_iff`: `I R̂` is integrally closed if and only if
  `I` is, under the same hypothesis.
* `Ideal.integralClosure_map_adicCompletion_pow_le_pow_iff` and
  `Ideal.integralClosure_map_adicCompletion_pow_add_eq_iff`: linear bounds on, and stability of, the
  integral closures of the powers of `I` can be checked after completion if `J ≤ √I`.
* `Ideal.exists_forall_integralClosure_pow_add_le_of_forall_minimalPrimes_adicCompletion`: over a
  Noetherian ring whose completion `R̂` along an ideal in the Jacobson radical is reduced, linear
  bounds for the images of `I` in the quotients of `R̂` by its minimal primes give one for `I`.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Lemma 9.1.1 and the proof of Theorem 9.1.2.
  The theorem is due to D. Rees.
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R] {I J : Ideal R}

section Radical

variable (hJ : J.FG) (hJI : J ≤ I.radical)
include hJ hJI

/-- If `J` is finitely generated and `J ≤ √I`, then every ideal containing a power of `I` contains
a power of `J`. -/
private theorem exists_pow_le_of_le_radical {K : Ideal R} {n : ℕ} (hK : I ^ n ≤ K) :
    ∃ N : ℕ, J ^ N ≤ K := by
  obtain ⟨N, hN⟩ := exists_pow_le_of_le_radical_of_fg hJI hJ
  exact ⟨N * n, pow_mul J N n ▸ (pow_right_mono hN n).trans hK⟩

/-- **Integral closure commutes with completion.** If `J` is finitely generated and `J ≤ √I`, then
the integral closure of the extension of `I` to the `J`-adic completion is the extension of the
integral closure of `I`: `(I R̂)‾ = I‾ R̂`. For a Noetherian local ring and `J` its maximal ideal
this is Huneke–Swanson, Lemma 9.1.1. -/
theorem integralClosure_map_adicCompletion :
    (I.map (algebraMap R (AdicCompletion J R))).integralClosure =
      I.integralClosure.map (algebraMap R (AdicCompletion J R)) := by
  refine integralClosure_map_of_comap_map_eq _
    (fun _ _ hK ↦ AdicCompletion.comap_map_algebraMap (exists_pow_le_of_le_radical hJ hJI hK))
    fun s ↦ ?_
  obtain ⟨N, hN⟩ := exists_pow_le_of_le_radical_of_fg hJI hJ
  exact (AdicCompletion.exists_sub_algebraMap_mem_map_pow hJ N s).imp fun _ h ↦ map_mono hN h

/-- The integral closures of the powers of `I` commute with `J`-adic completion if `J` is finitely
generated and `J ≤ √I`: `((I R̂) ^ n)‾ = (I ^ n)‾ R̂`. -/
theorem integralClosure_map_adicCompletion_pow (n : ℕ) :
    ((I.map (algebraMap R (AdicCompletion J R))) ^ n).integralClosure =
      (I ^ n).integralClosure.map (algebraMap R (AdicCompletion J R)) := by
  rw [← Ideal.map_pow]
  refine integralClosure_map_adicCompletion hJ (hJI.trans ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [radical_top]
  · rw [I.radical_pow hn]

/-- If `J` is finitely generated and `J ≤ √I`, then the extension of `I` to the `J`-adic completion
is integrally closed if and only if `I` is. -/
theorem integralClosure_map_adicCompletion_eq_self_iff :
    (I.map (algebraMap R (AdicCompletion J R))).integralClosure =
      I.map (algebraMap R (AdicCompletion J R)) ↔ I.integralClosure = I := by
  rw [integralClosure_map_adicCompletion hJ hJI]
  refine ⟨fun h ↦ le_antisymm ?_ (le_integralClosure I), fun h ↦ by rw [h]⟩
  exact (AdicCompletion.map_algebraMap_le_map_algebraMap_iff
    (exists_pow_le_of_le_radical hJ hJI (pow_one I).le)).mp h.le

/-- If `J` is finitely generated and `J ≤ √I`, then an inclusion `(I ^ m)‾ ≤ I ^ n` can be checked
in the `J`-adic completion. -/
theorem integralClosure_map_adicCompletion_pow_le_pow_iff {m n : ℕ} :
    ((I.map (algebraMap R (AdicCompletion J R))) ^ m).integralClosure ≤
      (I.map (algebraMap R (AdicCompletion J R))) ^ n ↔ (I ^ m).integralClosure ≤ I ^ n := by
  rw [integralClosure_map_adicCompletion_pow hJ hJI, ← Ideal.map_pow,
    AdicCompletion.map_algebraMap_le_map_algebraMap_iff
      (exists_pow_le_of_le_radical hJ hJI le_rfl)]

/-- If `J` is finitely generated and `J ≤ √I`, then an equality `(I ^ (n + k))‾ = I ^ n * (I ^ k)‾`
can be checked in the `J`-adic completion. -/
theorem integralClosure_map_adicCompletion_pow_add_eq_iff {n k : ℕ} :
    ((I.map (algebraMap R (AdicCompletion J R))) ^ (n + k)).integralClosure =
      (I.map (algebraMap R (AdicCompletion J R))) ^ n *
        ((I.map (algebraMap R (AdicCompletion J R))) ^ k).integralClosure ↔
      (I ^ (n + k)).integralClosure = I ^ n * (I ^ k).integralClosure := by
  rw [integralClosure_map_adicCompletion_pow hJ hJI, integralClosure_map_adicCompletion_pow hJ hJI,
    ← Ideal.map_pow, ← Ideal.map_mul, le_antisymm_iff, le_antisymm_iff,
    AdicCompletion.map_algebraMap_le_map_algebraMap_iff
      (exists_pow_le_of_le_radical hJ hJI (n := n + k)
        (pow_add I n k ▸ mul_mono_right (le_integralClosure _))),
    AdicCompletion.map_algebraMap_le_map_algebraMap_iff
      (exists_pow_le_of_le_radical hJ hJI (le_integralClosure (I ^ (n + k))))]

end Radical

/-- **Reduction of Rees's theorem to quotients of the completion by minimal primes.** Let `R` be a
Noetherian ring and `J` an ideal in its Jacobson radical such that the `J`-adic completion `R̂` is
reduced, and let `I` be an ideal of `R`. If for every minimal prime `P` of `R̂` the image `I'` of
`I` in the domain `R̂ ⧸ P` has a `k` with `(I' ^ (n + k))‾ ≤ I' ^ n` for all `n`, then `I` has a
`k` with `(I ^ (n + k))‾ ≤ I ^ n` for all `n`. For a Noetherian local ring and `J` its maximal
ideal, where the hypothesis `hJ` is `(IsLocalRing.ringJacobson_eq_maximalIdeal R).ge` and the
`R̂ ⧸ P` are complete local domains, this is a step of Huneke–Swanson, proof of Theorem 9.1.2, (1)
⇒ (2). -/
theorem exists_forall_integralClosure_pow_add_le_of_forall_minimalPrimes_adicCompletion
    [IsNoetherianRing R] [IsReduced (AdicCompletion J R)] (hJ : J ≤ Ring.jacobson R)
    (h : ∀ P ∈ minimalPrimes (AdicCompletion J R), ∃ k, ∀ n,
      ((I.map (algebraMap R (AdicCompletion J R ⧸ P))) ^ (n + k)).integralClosure ≤
        (I.map (algebraMap R (AdicCompletion J R ⧸ P))) ^ n) :
    ∃ k, ∀ n, (I ^ (n + k)).integralClosure ≤ I ^ n := by
  have := AdicCompletion.faithfullyFlat_of_le_jacobson hJ
  obtain ⟨k, hk⟩ := exists_forall_integralClosure_pow_add_le_of_forall_minimalPrimes
    (I := I.map (algebraMap R (AdicCompletion J R))) fun P hP ↦ by
      simpa only [map_map, Quotient.mk_comp_algebraMap] using h P hP
  exact ⟨k, fun n ↦ integralClosure_le_of_faithfullyFlat (AdicCompletion J R) <| by
    simpa only [Ideal.map_pow] using hk n⟩

end Ideal

end
