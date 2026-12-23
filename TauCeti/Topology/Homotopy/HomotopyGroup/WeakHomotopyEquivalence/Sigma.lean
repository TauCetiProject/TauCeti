/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.PathComponent
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Weak homotopy equivalences out of disjoint unions over path components

A space is weakly equivalent to a disjoint union of path-connected spaces, one for each of its path
components, as soon as each summand is sent into its path component by a map bijective on the
positive-dimensional homotopy groups
(`ContinuousMap.isWeakHomotopyEquivalence_sigma_of_forall_bijective`): the map is a bijection on
path components, and on `πₙ₊₁` it is the map of a summand, since the inclusion of a summand into the
disjoint union is bijective there (`HomotopyGroup.bijective_map_sigmaMk`).

Such maps arise from a weak homotopy equivalence `h : Z → pathComponent y` onto a path component,
followed by the inclusion of the path component. That composite is bijective on `πₙ₊₁` at every
point (`ContinuousMap.IsWeakHomotopyEquivalence.map_subtypeVal_comp_bijective`), since the
inclusion of a path component is (`HomotopyGroup.bijective_map_subtypeVal_of_pathComponent_subset`).

## Main results

* `ContinuousMap.IsWeakHomotopyEquivalence.map_subtypeVal_comp_bijective`: a weak homotopy
  equivalence onto a path component, followed by its inclusion, is bijective on `πₙ₊₁`.
* `ContinuousMap.isWeakHomotopyEquivalence_sigma_of_forall_bijective`: path-connected
  approximations of the path components of a space assemble into a weak homotopy equivalence from
  their disjoint union.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Proposition 4.13, where a CW approximation of a space that is not path-connected is
  the disjoint union of approximations of its path components.
-/

public section

open scoped Topology.Homotopy

namespace ContinuousMap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A weak homotopy equivalence onto a path component of `Y`, followed by the inclusion of the path
component, is bijective on `πₙ₊₁` at every point. -/
theorem IsWeakHomotopyEquivalence.map_subtypeVal_comp_bijective {y : Y}
    {h : C(Z, pathComponent y)} (hh : h.IsWeakHomotopyEquivalence) (n : ℕ) (p : Z) :
    Function.Bijective (HomotopyGroup.map (N := Fin (n + 1)) ((ContinuousMap.subtypeVal _).comp h)
      (rfl : _ = (ContinuousMap.subtypeVal _).comp h p)) := by
  have hcomp : HomotopyGroup.map (N := Fin (n + 1)) ⟨Subtype.val, continuous_subtypeVal⟩ rfl ∘
      HomotopyGroup.map (x := p) h rfl =
      HomotopyGroup.map ((ContinuousMap.subtypeVal _).comp h) rfl :=
    HomotopyGroup.map_comp_map_of_comp_eq rfl _ _ _
  rw [← hcomp]
  exact (HomotopyGroup.bijective_map_subtypeVal_of_pathComponent_subset
    (pathComponent_congr (h p).property).subset rfl).comp (hh.map_bijective _ p)

/-- **Approximations of the path components assemble into a weak homotopy equivalence.** Let `W c`
be path-connected spaces indexed by the path components `c` of `X`, and `h c : W c → X` maps into
`c` that are bijective on `πₙ₊₁` at every point. Then the map from the disjoint union `Σ c, W c`
to `X` which is `h c` on the summand of `c` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_sigma_of_forall_bijective {W : ZerothHomotopy X → Type*}
    [∀ c, TopologicalSpace (W c)] [∀ c, PathConnectedSpace (W c)] (h : ∀ c, C(W c, X))
    (hc : ∀ c p, ZerothHomotopy.mk (h c p) = c)
    (hb : ∀ c n p, Function.Bijective
      (HomotopyGroup.map (N := Fin (n + 1)) (h c) (rfl : h c p = h c p))) :
    (ContinuousMap.sigma h).IsWeakHomotopyEquivalence := by
  refine isWeakHomotopyEquivalence_iff_joined.2 ⟨fun y ↦ ?_, fun a b hab ↦ ?_, fun n p ↦ ?_⟩
  · -- A point of the summand of the path component of `y` goes to a point joined to `y`.
    obtain ⟨p⟩ := PathConnectedSpace.nonempty (X := W (ZerothHomotopy.mk y))
    exact ⟨⟨_, p⟩, Quotient.exact (hc _ p)⟩
  · -- Points with joined images lie in the same summand, which is path-connected.
    obtain ⟨c, a⟩ := a
    obtain ⟨c', b⟩ := b
    obtain rfl : c = c' := (hc c a).symm.trans ((ZerothHomotopy.sound hab.somePath).trans (hc c' b))
    exact (PathConnectedSpace.joined a b).map continuous_sigmaMk
  · -- On `πₙ₊₁` the map is the inverse of the inclusion of the summand of `p`, a bijection,
    -- followed by the map of that summand.
    obtain ⟨c, p⟩ := p
    have hcomp : HomotopyGroup.map (N := Fin (n + 1)) (x := (⟨c, p⟩ : Σ c, W c))
          (ContinuousMap.sigma h) rfl ∘
        HomotopyGroup.map (x := p) (ContinuousMap.sigmaMk (X := W) c) rfl =
        HomotopyGroup.map (h c) (rfl : h c p = h c p) :=
      HomotopyGroup.map_comp_map_of_comp_eq rfl _ _ _
    have := hb c n p
    rw [← hcomp] at this
    exact (Function.Bijective.of_comp_iff _ (HomotopyGroup.bijective_map_sigmaMk c p)).1 this

end ContinuousMap
