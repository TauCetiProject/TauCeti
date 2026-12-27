/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Ideal.GoingDown
public import TauCeti.RingTheory.CohenMacaulay.Big
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.KrullDimension.Fiber

/-!
# Balanced big Cohen–Macaulay modules over flat local extensions and completions

Let `R → S` be a local homomorphism of local rings with `S` Noetherian which satisfies going down,
for instance a flat one, under which the maximal ideal of `R` generates an `𝔪_S`-primary ideal.
Then `dim S = dim R` and systems of parameters of `R` map to systems of parameters of `S`, so a
balanced big Cohen–Macaulay `S`-module is a balanced big Cohen–Macaulay `R`-module. The main
example is the `𝔪`-adic completion `R̂` of a Noetherian local ring `R`: a balanced big
Cohen–Macaulay `R̂`-module, in particular a balanced big Cohen–Macaulay `R̂`-algebra, is one for
`R`. This reduces the construction of balanced big Cohen–Macaulay algebras to complete local rings,
and, through faithfully flat extensions with `𝔪_R S = 𝔪_S`, to complete local rings with large
residue fields.

## Main results

* `Module.IsBalancedBigCohenMacaulay.restrictScalars_of_hasGoingDown`: balanced big
  Cohen–Macaulay modules descend along a local homomorphism with going down whose closed fibre
  has dimension zero.
* `Module.IsBalancedBigCohenMacaulay.restrictScalars_adicCompletion`: a balanced big
  Cohen–Macaulay module over the completion of a Noetherian local ring is balanced big
  Cohen–Macaulay over the ring.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), §4.2, first
  paragraph.
-/

public section

open IsLocalRing

namespace Module.IsBalancedBigCohenMacaulay

variable {R : Type*} [CommRing R] [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A balanced big Cohen–Macaulay module over `S` is balanced big Cohen–Macaulay over `R` along a
homomorphism `R → S` of local rings satisfying going down, for instance a flat one, with `S`
Noetherian, under which the maximal ideal of `R` generates an `𝔪_S`-primary ideal. -/
theorem restrictScalars_of_hasGoingDown {S : Type*} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] [Algebra R S] [Algebra.HasGoingDown R S] [Module S M]
    [IsScalarTower R S M] (h : IsBalancedBigCohenMacaulay S M)
    (hrad : ((maximalIdeal R).map (algebraMap R S)).radical = maximalIdeal S) :
    IsBalancedBigCohenMacaulay R M :=
  h.restrictScalars hrad
    (TauCeti.ringKrullDim_eq_of_hasGoingDown_of_radical_map_maximalIdeal_eq hrad)

/-- A balanced big Cohen–Macaulay module over the `𝔪`-adic completion `R̂` of a Noetherian local
ring `R` is balanced big Cohen–Macaulay over `R`. -/
theorem restrictScalars_adicCompletion [IsNoetherianRing R]
    [Module (AdicCompletion (maximalIdeal R) R) M]
    [IsScalarTower R (AdicCompletion (maximalIdeal R) R) M]
    (h : IsBalancedBigCohenMacaulay (AdicCompletion (maximalIdeal R) R) M) :
    IsBalancedBigCohenMacaulay R M :=
  h.restrictScalars
    (by rw [← AdicCompletion.maximalIdeal_eq_map, (maximalIdeal.isMaximal _).isPrime.radical])
    (TauCeti.AdicCompletion.ringKrullDim_eq le_rfl)

end Module.IsBalancedBigCohenMacaulay
