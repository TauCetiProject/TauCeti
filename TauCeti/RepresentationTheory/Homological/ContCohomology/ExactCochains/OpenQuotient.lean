/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.Subquotients
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains.Basic

/-!
# Quotients by open subrepresentations are discrete

Let `X` be a topological representation of a topological group `G` and `W ⊆ X` an invariant
submodule that is open in `X`. Then the quotient `X/W`, with the quotient topology, is discrete, and
the short complex `0 → W → X → X/W → 0` (`TopRep.subquotientShortComplex`) is topologically short
exact as soon as `G` acts jointly continuously on `X`: the inclusion is an embedding, and every
set-theoretic section of `X → X/W` is continuous because `X/W` is discrete. So continuous cohomology
has a long exact sequence for it (`CategoryTheory.ShortComplex.TopShortExact.delta`).

The main instance is a lattice `T` in a `ℚ_p`-vector space `V`: `T` is open in `V`, so `W = V/T`
is a discrete torsion module and `0 → T → V → V/T → 0` is topologically short exact
(ArithmeticGaloisDuality, R02.1.3, *Cohomology of the discrete quotient `W = V/T`*).

## Main definitions

* `TopRep.subquotientShortComplex X W hW`: the short complex `0 → W → X → X/W → 0`.

## Main results

* `TopRep.discreteTopology_quotient`: the quotient by an open invariant submodule is discrete.
* `TopRep.topShortExact_subquotientShortComplex`: for `W` open and a jointly continuous action on
  `X`, `0 → W → X → X/W → 0` is topologically short exact.
-/

public section

open CategoryTheory Topology

namespace TopRep

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R] {G : Type v} [Group G]

/-- **The quotient by an open invariant submodule is discrete**: the class of `x` pulls back to the
open coset `x + W`. -/
theorem discreteTopology_quotient (X : TopRep.{v} R G) (W : Submodule R X.V)
    (hW : ∀ g x, x ∈ W → X.ρ g x ∈ W) (hWo : IsOpen (W : Set X)) :
    DiscreteTopology (quotient X W hW) :=
  QuotientAddGroup.discreteTopology (N := W.toAddSubgroup) hWo

/-- The short complex `0 → W → X → X/W → 0` of an invariant submodule `W` of a topological
representation `X`, with the subspace and quotient topologies. -/
@[expose] noncomputable def subquotientShortComplex (X : TopRep.{v} R G) (W : Submodule R X.V)
    (hW : ∀ g x, x ∈ W → X.ρ g x ∈ W) : ShortComplex (TopRep.{v} R G) :=
  ShortComplex.mk (subrepresentationι X W hW) (quotientπ X W hW) (by
    ext x
    change (quotientπ X W hW).hom ((subrepresentationι X W hW).hom x) = 0
    rw [quotientπ_apply, subrepresentationι_apply, Submodule.Quotient.mk_eq_zero]
    exact x.property)

/-- The first term of `0 → W → X → X/W → 0` is the subrepresentation `W`. -/
@[simp]
theorem subquotientShortComplex_X₁ (X : TopRep.{v} R G) (W : Submodule R X.V)
    (hW : ∀ g x, x ∈ W → X.ρ g x ∈ W) :
    (subquotientShortComplex X W hW).X₁ = subrepresentation X W hW :=
  (rfl)

/-- The middle term of `0 → W → X → X/W → 0` is `X`. -/
@[simp]
theorem subquotientShortComplex_X₂ (X : TopRep.{v} R G) (W : Submodule R X.V)
    (hW : ∀ g x, x ∈ W → X.ρ g x ∈ W) : (subquotientShortComplex X W hW).X₂ = X :=
  (rfl)

/-- The last term of `0 → W → X → X/W → 0` is the quotient `X/W`. -/
@[simp]
theorem subquotientShortComplex_X₃ (X : TopRep.{v} R G) (W : Submodule R X.V)
    (hW : ∀ g x, x ∈ W → X.ρ g x ∈ W) :
    (subquotientShortComplex X W hW).X₃ = quotient X W hW :=
  (rfl)

/-- The first map of `0 → W → X → X/W → 0` is the inclusion. -/
@[simp]
theorem subquotientShortComplex_f (X : TopRep.{v} R G) (W : Submodule R X.V)
    (hW : ∀ g x, x ∈ W → X.ρ g x ∈ W) :
    (subquotientShortComplex X W hW).f = subrepresentationι X W hW :=
  (rfl)

/-- The second map of `0 → W → X → X/W → 0` is the projection. -/
@[simp]
theorem subquotientShortComplex_g (X : TopRep.{v} R G) (W : Submodule R X.V)
    (hW : ∀ g x, x ∈ W → X.ρ g x ∈ W) :
    (subquotientShortComplex X W hW).g = quotientπ X W hW :=
  (rfl)

/-- **Open subrepresentations give topologically short exact sequences.** If `W` is open in `X` and
`G` acts jointly continuously on `X`, then `0 → W → X → X/W → 0` is topologically short exact: the
inclusion is an embedding, the sequence is exact in the middle, and every section of the
projection is continuous because `X/W` is discrete. -/
theorem topShortExact_subquotientShortComplex [TopologicalSpace G] (X : TopRep.{v} R G)
    (W : Submodule R X.V) (hW : ∀ g x, x ∈ W → X.ρ g x ∈ W) (hWo : IsOpen (W : Set X))
    (hρ : Continuous fun p : G × X ↦ X.ρ p.1 p.2) :
    (subquotientShortComplex X W hW).TopShortExact := by
  have : DiscreteTopology (subquotientShortComplex X W hW).X₃ :=
    discreteTopology_quotient X W hW hWo
  refine ⟨?_, ?_, ?_, hρ⟩
  · change IsEmbedding (subrepresentationι X W hW).hom
    convert IsEmbedding.subtypeVal (p := (· ∈ W)) using 1
    ext x
    exact subrepresentationι_apply X W hW x
  · change Function.Exact (subrepresentationι X W hW).hom (quotientπ X W hW).hom
    intro (y : X)
    rw [quotientπ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨fun hy ↦ ⟨⟨y, hy⟩, subrepresentationι_apply X W hW _⟩, ?_⟩
    rintro ⟨x, rfl⟩
    rw [subrepresentationι_apply]
    exact x.property
  · exact ⟨Function.surjInv (quotientπ_surjective X W hW), continuous_of_discreteTopology,
      Function.surjInv_eq (quotientπ_surjective X W hW)⟩

end TopRep
