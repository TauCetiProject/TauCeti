/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.InfiniteCyclic
public import TauCeti.GroupTheory.Perm.OrbitPrimitive
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# First cohomology of a height shift

Suppose a permutation `T` of components raises an integer coordinate by one.
On functions on the components, pullback by `T` minus the identity has a right inverse
given by signed orbit sums starting at coordinate zero. For ultrametric coefficients
this preserves every uniform bound. Thus the first cohomology of the infinite cyclic
action vanishes both on all functions and on bounded functions.

This distinguishes the two coefficient spaces in descent along the central quotient
of the Drinfeld tower (Colmez–Dospinescu–Nizioł, *Factorisation de la cohomologie
étale p-adique de la tour de Drinfeld*, §5). For a height shift by two, take the
coordinate to be height divided by two with Euclidean rounding. For inverse pullback
use the permutation of the arguments and reverse the sign of the coordinate.
-/

public section

namespace Rep.InfiniteCyclicGroup

open CategoryTheory Limits
open scoped BoundedContinuousFunction

universe u

variable {k G : Type u} [CommRing k] [CommGroup G] {g : G} (A : Rep k G)
  {X E : Type*} (T : Equiv.Perm X) (h : X → ℤ)

/-- First cohomology vanishes on the full product of coefficient groups when the
generator acts by a height shift. The coordinates need only be additive. -/
theorem isZero_groupCohomology_one_of_shift [AddCommGroup E]
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (hg' : ¬IsOfFinOrder g)
    (hh : ∀ x, h (T x) = h x + 1) (e : A ≃+ (X → E))
    (he : ∀ v x, e (A.ρ g v) x = e v (T x)) :
    IsZero (groupCohomology A 1) := by
  rw [isZero_groupCohomology_one_iff_surjective A hg hg']
  intro a
  refine ⟨e.symm (T.orbitPrimitive h (e a)), e.injective ?_⟩
  funext x
  rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, Pi.sub_apply, he, e.apply_symm_apply]
  exact T.orbitPrimitive_apply_sub h hh (e a) x

/-- First cohomology also vanishes on bounded functions on the discrete component
set for ultrametric coefficients. -/
theorem isZero_groupCohomology_one_of_bounded_shift [TopologicalSpace X] [DiscreteTopology X]
    [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (hg' : ¬IsOfFinOrder g)
    (hh : ∀ x, h (T x) = h x + 1) (e : A ≃+ (X →ᵇ E))
    (he : ∀ v x, e (A.ρ g v) x = e v (T x)) :
    IsZero (groupCohomology A 1) := by
  rw [isZero_groupCohomology_one_iff_surjective A hg hg']
  intro a
  let f := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (T.orbitPrimitive h (e a)) ‖e a‖ (T.norm_orbitPrimitive_le h (e a).norm_coe_le_norm)
  refine ⟨e.symm f, e.injective ?_⟩
  ext x
  rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, sub_apply,
    he, e.apply_symm_apply]
  simpa only [f, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete] using
    T.orbitPrimitive_apply_sub h hh (e a) x

end Rep.InfiniteCyclicGroup
