/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.RepresentationTheory.Smooth.Coinvariants.Exact
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Basic
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Exactness of the Jacquet functor

Let `N` be a normal subgroup of a topological group `P` which is the union of a directed family of
compact subgroups `K i` whose pro-orders are invertible in the coefficient ring `A`. This is the
case for the unipotent radical of a parabolic subgroup of a `p`-adic reductive group if `p` is a
unit in `A`. Then the Jacquet functor `V ↦ V_N` is exact, since it is the composite of the functor
of coinvariants, which is exact by Jacquet's lemma, and of a restriction functor.

## Main results

* `TauCeti.SmoothRep.jacquetMk_eq_zero_iff_exists_smoothAverage_eq_zero`: Jacquet's lemma for the
  Jacquet module.
* `TauCeti.SmoothRep.preservesFiniteLimits_jacquetFunctor`,
  `TauCeti.SmoothRep.preservesHomology_jacquetFunctor`,
  `TauCeti.SmoothRep.shortExact_map_jacquetFunctor`: the Jacquet functor is exact.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Propositions 3.2.1 and 3.2.3.
-/

public section

open CategoryTheory Limits

namespace TauCeti.SmoothRep

open Representation

universe w u v v'

variable {A : Type u} [CommRing A] {P : Type v} [Group P] [TopologicalSpace P]
  [SeparatelyContinuousMul P] {M : Type v'} [Group M] [TopologicalSpace M]
  {N : Subgroup P} [N.Normal] (φ : M →ₜ* P)
  {ι : Type*} {K : ι → Subgroup P} [∀ i, CompactSpace (K i)]

/-- **Jacquet's lemma for the Jacquet module.** If `N` is the union of a directed family of compact
subgroups `K i` of invertible pro-order, then a vector dies in the Jacquet module `V_N` if and only
if its average over some `K i` is zero. -/
theorem jacquetMk_eq_zero_iff_exists_smoothAverage_eq_zero [Nonempty ι]
    (hK : Directed (· ≤ ·) K)
    (hN : N = ⨆ i, K i) (hA : ∀ i, HasUnitProOrder A (K i)) (V : SmoothRep.{w} A P) (v : V.obj) :
    (jacquetMk A N φ V).hom.hom v = 0 ↔
      ∃ i, smoothAverage (V.obj.ρ.comp (K i).subtype) (hA i) v = 0 := by
  rw [jacquetMk_eq_zero_iff]
  exact V.obj.ρ.mem_coinvariantsKer_comp_subtype_iff_exists_smoothAverage_eq_zero hK hN hA

/-- **The Jacquet functor is left exact** if `N` is the union of a directed family of compact
subgroups of invertible pro-order. -/
theorem preservesFiniteLimits_jacquetFunctor (hK : Directed (· ≤ ·) K) (hN : N = ⨆ i, K i)
    (hA : ∀ i, HasUnitProOrder A (K i)) : PreservesFiniteLimits (jacquetFunctor.{w} A N φ) :=
  have := preservesFiniteLimits_quotientToCoinvariantsFunctor.{w} hK hN hA
  -- By definition, `jacquetFunctor` is this composite.
  inferInstanceAs (PreservesFiniteLimits (quotientToCoinvariantsFunctor A N ⋙ resFunctor A _))

/-- **The Jacquet functor is exact** if `N` is the union of a directed family of compact subgroups
of invertible pro-order: it preserves homology. -/
theorem preservesHomology_jacquetFunctor (hK : Directed (· ≤ ·) K) (hN : N = ⨆ i, K i)
    (hA : ∀ i, HasUnitProOrder A (K i)) : (jacquetFunctor.{w} A N φ).PreservesHomology :=
  have := preservesFiniteLimits_jacquetFunctor.{w} φ hK hN hA
  inferInstance

/-- **The Jacquet functor preserves short exact sequences** if `N` is the union of a directed family
of compact subgroups of invertible pro-order. -/
theorem shortExact_map_jacquetFunctor (hK : Directed (· ≤ ·) K) (hN : N = ⨆ i, K i)
    (hA : ∀ i, HasUnitProOrder A (K i)) {S : ShortComplex (SmoothRep.{w} A P)}
    (hS : S.ShortExact) : (S.map (jacquetFunctor A N φ)).ShortExact :=
  have := preservesFiniteLimits_jacquetFunctor.{w} φ hK hN hA
  hS.map_of_exact _

end TauCeti.SmoothRep
