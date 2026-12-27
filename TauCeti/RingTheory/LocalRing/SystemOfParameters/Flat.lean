/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Ideal.GoingDown
public import TauCeti.RingTheory.LocalRing.SystemOfParameters.Basic
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.KrullDimension.Fiber

/-!
# Systems of parameters along flat local homomorphisms and completion

Let `R → S` be a local homomorphism of local rings with `S` Noetherian which satisfies going down,
for instance a flat one, and suppose that the extension `𝔪_R S` of the maximal ideal of `R` is
`𝔪_S`-primary, that is, its radical is `𝔪_S`. Then the closed fibre `S ⧸ 𝔪_R S` has dimension
zero, so the dimension formula gives `dim S = dim R`
(`TauCeti.ringKrullDim_eq_of_hasGoingDown_of_radical_map_maximalIdeal_eq`), and every system of
parameters of `R` maps to a system of parameters of `S` (`TauCeti.IsSystemOfParameters.map`). The
main example is the `𝔪`-adic completion `R̂` of a Noetherian local ring `R`, whose maximal ideal is
`𝔪 R̂`.

These transports let a balanced big Cohen–Macaulay module over `S` be regarded as one over `R`,
which reduces the construction of balanced big Cohen–Macaulay algebras to complete local rings.

## Main results

* `TauCeti.IsSystemOfParameters.map_of_hasGoingDown`: such a homomorphism maps systems of
  parameters to systems of parameters.
* `TauCeti.IsSystemOfParameters.map_adicCompletion`: systems of parameters of a Noetherian local
  ring are systems of parameters of its completion.

## References

* H. Matsumura, *Commutative Ring Theory*, Theorem 15.1.
* [Stacks Project, Lemma 10.112.7](https://stacks.math.columbia.edu/tag/00ON)
-/

public section

open IsLocalRing Ideal

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S]

namespace IsSystemOfParameters

variable {xs : List R}

/-- A local homomorphism `R → S` satisfying going down, for instance a flat one, with `S`
Noetherian, under which the maximal ideal of `R` generates an `𝔪_S`-primary ideal, maps systems of
parameters of `R` to systems of parameters of `S`. -/
theorem map_of_hasGoingDown [IsNoetherianRing S] [Algebra.HasGoingDown R S]
    (h : IsSystemOfParameters R xs)
    (hrad : ((maximalIdeal R).map (algebraMap R S)).radical = maximalIdeal S) :
    IsSystemOfParameters S (xs.map (algebraMap R S)) :=
  h.map hrad (ringKrullDim_eq_of_hasGoingDown_of_radical_map_maximalIdeal_eq hrad)

/-- A system of parameters of a Noetherian local ring `R` is a system of parameters of its
`𝔪`-adic completion `R̂`: the maximal ideal of `R̂` is `𝔪 R̂`, and `dim R̂ = dim R`. -/
theorem map_adicCompletion [IsNoetherianRing R] (h : IsSystemOfParameters R xs) :
    IsSystemOfParameters (AdicCompletion (maximalIdeal R) R)
      (xs.map (algebraMap R (AdicCompletion (maximalIdeal R) R))) :=
  h.map (by rw [← AdicCompletion.maximalIdeal_eq_map]; exact IsPrime.radical inferInstance)
    (AdicCompletion.ringKrullDim_eq le_rfl)

end IsSystemOfParameters

end TauCeti
