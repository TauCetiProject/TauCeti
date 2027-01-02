/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.Ideal.IntegralClosure

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Ideal.IntegralClosure.LinearBound
import TauCeti.RingTheory.Ideal.IntegralClosure.PowerStability
import TauCeti.RingTheory.Nagata.CompleteLocal
import TauCeti.RingTheory.ReesAlgebra.IntegralClosure

/-!
# Rees's theorem on analytically unramified local rings

A Noetherian local ring `R` with maximal ideal `𝔪` is *analytically unramified* if its completion
`R̂ = AdicCompletion 𝔪 R` is reduced. Rees characterized these rings by the growth of the integral
closures `(I ^ n)‾` of the powers of ideals: `R̂` is reduced if and only if every ideal `I` has a
`k` with `(I ^ (n + k))‾ ≤ I ^ n` for all `n`, and it suffices to have this for one ideal whose
radical is `𝔪`.

The bound comes from complete local domains, whose power series Rees algebras are again complete
local domains and therefore have finite normalization. A complete reduced local ring is treated
through its quotients by minimal primes, and `R` through the faithfully flat extension `R → R̂`.

As a consequence, over an analytically unramified local ring the integral closure of the Rees
algebra `R[It]` in `R[t]` is a finite `R[It]`-module, for every ideal `I`, and the integral closures
of all powers of `I` are determined by finitely many of them.

## Main results

* `Ideal.exists_forall_integralClosure_pow_add_eq_of_isAdicComplete`: in a complete reduced
  Noetherian local ring, for instance a complete Noetherian local domain, every ideal `I` has a `k`
  with `(I ^ (n + k))‾ = I ^ n * (I ^ k)‾` for all `n`.
* `TauCeti.tfae_isReduced_adicCompletion_maximalIdeal`: Rees's characterization of analytically
  unramified local rings.
* `Ideal.finite_integralClosure_reesAlgebra_of_isReduced_adicCompletion`: the integral closure of
  `R[It]` in `R[t]` is a finite `R[It]`-module if `R̂` is reduced.
* `Ideal.exists_forall_integralClosure_pow_add_eq_and_pow_eq_of_isReduced_adicCompletion`: if `R̂`
  is reduced, there is `ℓ` with `(I ^ (n + ℓ))‾ = I ^ n * (I ^ ℓ)‾` and
  `((I ^ ℓ)‾) ^ n = (I ^ (ℓ * n))‾` for all `n`.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Propositions 5.2.5 and 5.3.4, Theorem 9.1.2
  and Corollary 9.2.1. The characterization is due to D. Rees.
-/

public section

open IsLocalRing Polynomial

namespace Ideal

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- In a complete reduced Noetherian local ring, the integral closures of the powers of an ideal `I`
are eventually the powers of `I` times a fixed one: there is `k` with
`(I ^ (n + k))‾ = I ^ n * (I ^ k)‾` for all `n`. For a complete local domain this is
Huneke–Swanson, Proposition 5.3.4 (1). -/
theorem exists_forall_integralClosure_pow_add_eq_of_isAdicComplete [IsReduced R]
    [IsAdicComplete (maximalIdeal R) R] (I : Ideal R) :
    ∃ k, ∀ n, (I ^ (n + k)).integralClosure = I ^ n * (I ^ k).integralClosure := by
  -- It suffices to bound the closures linearly, and this can be done modulo the minimal primes.
  refine ((tfae_finite_integralClosure_reesAlgebra I).out 2 3).mp <|
    exists_forall_integralClosure_pow_add_le_of_forall_minimalPrimes fun P hP ↦ ?_
  have : P.IsPrime := hP.1.1
  -- `R ⧸ P` is a complete local domain, and so is the power series Rees algebra of every ideal
  -- of it. Hence that algebra is Japanese.
  have : IsLocalRing (R ⧸ P) := .of_surjective' _ Quotient.mk_surjective
  have := IsAdicComplete.of_finite_of_isLocalRing R (R ⧸ P)
  obtain ⟨k, hk⟩ := exists_integralClosure_pow_add_eq_of_isN1_reesPowerSeries
    (I := I.map (Quotient.mk P))
  exact ⟨k, fun n ↦ (hk n).trans_le mul_le_left⟩

end Ideal

namespace TauCeti

open Ideal

/-- **Rees's characterization of analytically unramified local rings.** For a Noetherian local ring
`R` with maximal ideal `𝔪` the following are equivalent (Huneke–Swanson, Theorem 9.1.2):

* the `𝔪`-adic completion of `R` is reduced;
* for every ideal `I` there is `k` with `(I ^ (n + k))‾ ≤ I ^ n` for all `n`;
* for some ideal `J` with radical `𝔪` there is `k` with `(J ^ (n + k))‾ ≤ J ^ n` for all `n`. -/
theorem tfae_isReduced_adicCompletion_maximalIdeal (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    List.TFAE [
      IsReduced (AdicCompletion (maximalIdeal R) R),
      ∀ I : Ideal R, ∃ k, ∀ n, (I ^ (n + k)).integralClosure ≤ I ^ n,
      ∃ J : Ideal R, J.radical = maximalIdeal R ∧
        ∃ k, ∀ n, (J ^ (n + k)).integralClosure ≤ J ^ n] := by
  tfae_have 1 → 2 := fun _ I ↦ by
    let f := algebraMap R (AdicCompletion (maximalIdeal R) R)
    obtain ⟨k, hk⟩ := exists_forall_integralClosure_pow_add_eq_of_isAdicComplete (I.map f)
    refine ⟨k, fun n ↦ ?_⟩
    -- The bound for the extension of `I` contracts along the faithfully flat map `f`.
    calc (I ^ (n + k)).integralClosure
        ≤ ((I ^ (n + k)).map f).integralClosure.comap f :=
          map_le_iff_le_comap.mp (map_integralClosure_le f _)
      _ ≤ ((I ^ n).map f).comap f := comap_mono <| by
          simpa only [Ideal.map_pow] using (hk n).trans_le mul_le_left
      _ = I ^ n := comap_map_eq_self_of_faithfullyFlat _
  tfae_have 2 → 3 := fun h ↦
    ⟨maximalIdeal R, (maximalIdeal.isMaximal R).isPrime.radical, h _⟩
  tfae_have 3 → 1 := fun ⟨_, hJ, h⟩ ↦
    isReduced_adicCompletion_maximalIdeal_of_forall_integralClosure_pow_add_le hJ h
  tfae_finish

end TauCeti

namespace Ideal

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [IsReduced (AdicCompletion (maximalIdeal R) R)]

/-- Over a Noetherian local ring with reduced completion, the integral closure of the Rees algebra
`R[It]` in `R[t]` is a finite `R[It]`-module for every ideal `I` (Huneke–Swanson,
Corollary 9.2.1). -/
theorem finite_integralClosure_reesAlgebra_of_isReduced_adicCompletion (I : Ideal R) :
    Module.Finite (reesAlgebra I) (_root_.integralClosure (reesAlgebra I) R[X]) := by
  have h := (TauCeti.tfae_isReduced_adicCompletion_maximalIdeal R).out 1 2
  exact ((tfae_finite_integralClosure_reesAlgebra I).out 1 2).mpr (h.mp inferInstance I)

/-- Over a Noetherian local ring with reduced completion, every ideal `I` has an `ℓ` such that
`(I ^ (n + ℓ))‾ = I ^ n * (I ^ ℓ)‾` for all `n`, and such that the powers of `(I ^ ℓ)‾` are
integrally closed: `((I ^ ℓ)‾) ^ n = (I ^ (ℓ * n))‾` (Huneke–Swanson, Proposition 5.2.5 and
Corollary 9.2.1). -/
theorem exists_forall_integralClosure_pow_add_eq_and_pow_eq_of_isReduced_adicCompletion
    (I : Ideal R) :
    ∃ ℓ, ∀ n, (I ^ (n + ℓ)).integralClosure = I ^ n * (I ^ ℓ).integralClosure ∧
      (I ^ ℓ).integralClosure ^ n = (I ^ (ℓ * n)).integralClosure :=
  have := finite_integralClosure_reesAlgebra_of_isReduced_adicCompletion I
  have ⟨ℓ, h⟩ := exists_forall_integralClosure_pow_add_eq_of_finite (I := I)
  ⟨ℓ, fun n ↦ ⟨h n, integralClosure_pow_pow_eq h n⟩⟩

end Ideal

end
