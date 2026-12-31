/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.RingTheory.Flat.FaithfullyFlat.SpanFinrank

/-!
# Generators of the maximal ideal along flat local homomorphisms

Let `R → S` be a flat homomorphism of local rings under which the maximal ideal `𝔪_R` of `R`
generates the maximal ideal `𝔪_S` of `S`. Then `𝔪_R` and `𝔪_S` have the same
`Submodule.spanFinrank`, which is the minimal number of generators of a finitely generated ideal and
`0` for an ideal that is not finitely generated. Indeed `R → S` is a local homomorphism, so it is
faithfully flat, and faithfully flat extension of a local ring preserves the `spanFinrank` of every
ideal (`Ideal.spanFinrank_map_eq_of_faithfullyFlat`).

The basic example is the completion of a Noetherian local ring at its maximal ideal, where Mathlib
proves the same equality as `AdicCompletion.spanFinrank_maximalIdeal_eq`.

## Main results

* `TauCeti.IsLocalRing.spanFinrank_maximalIdeal_eq_of_flat_of_map_maximalIdeal_eq`: the maximal
  ideals of `R` and `S` have the same `spanFinrank`.
-/

public section

namespace TauCeti.IsLocalRing

open _root_.IsLocalRing

variable {R S : Type*} [CommRing R] [CommSemiring S] [Algebra R S] [IsLocalRing R] [IsLocalRing S]

/-- Along a flat homomorphism of local rings under which the maximal ideal of `R` generates the
maximal ideal of `S`, the two maximal ideals have the same `Submodule.spanFinrank`: the minimal
number of generators if `𝔪_R` is finitely generated, and `0` otherwise. -/
theorem spanFinrank_maximalIdeal_eq_of_flat_of_map_maximalIdeal_eq [Module.Flat R S]
    (h : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) :
    (maximalIdeal S).spanFinrank = (maximalIdeal R).spanFinrank := by
  let : CommRing S := (algebraMap R S).commSemiringToCommRing
  have : IsLocalHom (algebraMap R S) := ((local_hom_tfae (algebraMap R S)).out 1 3).mpr h.le
  have : Module.FaithfullyFlat R S := .of_flat_of_isLocalHom
  rw [← h, Ideal.spanFinrank_map_eq_of_faithfullyFlat]

end TauCeti.IsLocalRing
