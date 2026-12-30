/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.CompleteSeparated.Basic
public import TauCeti.RingTheory.Huber.LocalizationTopology.RatLoc
import TauCeti.Topology.UniformSpace.Completion.Cardinality
import Mathlib.RingTheory.Localization.Cardinality

/-!
# Cardinality of a completed rational localisation

These bounds control the size of the rings on rational charts of an adic space.

* `TauCeti.Huber.PairOfDefinition.lift_mk_completionLocObj_le` bounds the cardinality of the
  completed localisation at a finite set of numerators and a denominator satisfying
  `HasDenominatorPower` for a pair of definition of a topological ring. The localisation
  away from the denominator may lie in a different universe from the base ring.
* `TauCeti.Huber.mk_ratLoc_le` gives the bound for the same data with `Localization.Away`.

## References

* P. Scholze, *Étale cohomology of diamonds*, proof of Proposition 4.4, pp. 20–21.
* `Dense.mk_completion_le_pow_aleph0` and `IsLocalization.lift_cardinalMk_le`.
-/

public section

namespace TauCeti.Huber

open Cardinal Filter Topology Uniformity

universe u v

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A) (T : Finset A) (s : A)

/-- For a pair of definition `P` of a topological ring `A`, finite numerators `T` and denominator
`s` satisfying `hden`, the completed rational localisation on a localisation `S` away from
`s` has cardinality at most `#A ^ ℵ₀` after lifting to a common universe. -/
theorem PairOfDefinition.lift_mk_completionLocObj_le (S : Type v) [CommRing S] [Algebra A S]
    [IsLocalization.Away s S] (hden : P.HasDenominatorPower T s S) :
    lift.{u} #(P.completionLocObj T s S hden).obj ≤ lift.{v} #A ^ ℵ₀ := by
  let _ := P.locUniformSpace T s S hden
  let _ := P.isUniformAddGroup_locUniformSpace T s S hden
  let _ := P.isTopologicalRing_locUniformSpace T s S hden
  let _ := P.isHuberRing_locUniformSpace T s S hden
  have : (𝓤 S).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  rw [P.completionLocObj_obj T s S hden, TopCommRingCat.coe_of]
  have h : #(UniformSpace.Completion S) ≤ #S ^ ℵ₀ :=
    dense_univ.mk_completion_le_pow_aleph0 (by rw [Cardinal.mk_univ])
  apply (lift_le.{u}.mpr h).trans
  rw [lift_power, lift_aleph0]
  exact power_le_power_right (IsLocalization.lift_cardinalMk_le (L := S) (Submonoid.powers s))

/-- For a pair of definition `P` of a topological ring `A`, finite numerators `T` and denominator
`s` satisfying `hden` on `Localization.Away s`, the cardinality of `ratLoc P T s hden` is at most
`#A ^ ℵ₀`. -/
theorem mk_ratLoc_le (hden : P.HasDenominatorPower T s (Localization.Away s)) :
    #(ratLoc P T s hden) ≤ #A ^ ℵ₀ := by
  let _ := P.locUniformSpace T s (Localization.Away s) hden
  let _ := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) hden
  let _ := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) hden
  have h := P.lift_mk_completionLocObj_le T s (Localization.Away s) hden
  rw [P.completionLocObj_obj T s (Localization.Away s) hden, TopCommRingCat.coe_of] at h
  simpa using h

end TauCeti.Huber
