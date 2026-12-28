/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Charts
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Second-countable spaces of points of schemes

Let `R` be a second-countable local topological ring with open units and continuous inversion on the
units, for instance `ℂ` or a local field, and `X` a scheme of finite type over `Spec k`. Then the
`R`-points of `X` are second-countable: they are covered by the points of finitely many affine open
charts, and the points of an affine chart are second-countable as its algebra is finitely generated.

Quasi-compactness is needed: the points of an uncountable disjoint union of copies of `Spec ℂ` are
an uncountable discrete space.

## Main results

* `TauCeti.SchemePointTopology.secondCountableTopology_of_quasiCompact`: the points of a scheme of
  finite type are second-countable.

## References

* A. Grothendieck, M. Raynaud, *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
  §§1.1–1.2, for the complex points of a scheme of finite type.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Topology

open scoped TauCeti.PointTopology

universe u

namespace TauCeti.SchemePointTopology

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) [TopologicalSpace R] [IsTopologicalSemiring R] [IsLocalRing R]
  [IsOpenUnits R] [SecondCountableTopology R]

/-- **The points of a scheme of finite type are second-countable**, over a second-countable local
topological ring with open units and continuous inversion on the units. -/
theorem secondCountableTopology_of_quasiCompact [QuasiCompact f] [LocallyOfFiniteType f] :
    SecondCountableTopology (Points (R := R) f) := by
  -- the points of an affine open are second-countable
  have haff {U : X.Opens} (hU : IsAffineOpen U) :
      SecondCountableTopology {x : Points (R := R) f | x.val (closedPoint R) ∈ U} := by
    let := f.sectionsAlgebra U
    have hi : hU.fromSpec ≫ f = Spec.algebraMap k (CommAlgCat.of k Γ(X, U)) :=
      f.fromSpec_toSpec hU
    have : Algebra.FiniteType k (CommAlgCat.of k Γ(X, U)) :=
      LocallyOfFiniteType.Spec_algebraMap_iff.mp (hi ▸ inferInstance)
    have he := isOpenEmbedding_chartPoint (R := R) f (.of k Γ(X, U)) hU.fromSpec hi
    have hr : Set.range (chartPoint (R := R) f (.of k Γ(X, U)) hU.fromSpec hi) =
        {x | x.val (closedPoint R) ∈ U} := by
      ext x
      rw [mem_range_chartPoint_iff_closedPoint, hU.opensRange_fromSpec, Set.mem_ofPred_eq]
    rw [← hr]
    exact he.toHomeomorph.symm.secondCountableTopology
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨s, hs, hsX⟩ := (isCompact_iff_finite_and_eq_biUnion_affineOpens (U := (⊤ : X.Opens))).1
    isCompact_univ
  have := hs.to_subtype
  have (U : s) := haff U.val.property
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun U : s ↦ {x : Points (R := R) f | x.val (closedPoint R) ∈ U.val.val})
    (fun U ↦ isOpen_setOf_apply_closedPoint_mem f
      IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range U.val.val) ?_
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hx : x.val (closedPoint R) ∈ (⊤ : X.Opens) := trivial
  rw [hsX] at hx
  simpa using hx

attribute [scoped instance] secondCountableTopology_of_quasiCompact

end TauCeti.SchemePointTopology
