/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.Subquotients
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic

/-!
# Subrepresentations and quotients of smooth discrete representations

An invariant submodule of a smooth discrete representation inherits its topology and action, and
the quotient by an invariant submodule carries the quotient topology and descended action. Both
remain smooth discrete representations. The quotient of an arbitrary topological representation
by an *open* invariant submodule is smooth discrete as soon as its orbit maps are continuous
(`TopRep.isSmoothDiscrete_quotient_of_isOpen`, bundled as `TopRep.quotientSmoothDiscrete`).
These constructions supply the subgroup and quotient coefficient modules used with continuous
cohomology.
-/

public section

namespace TauCeti

open TopRep

variable {R : Type*} [Ring R] [TopologicalSpace R]
  {G : Type*} [Monoid G] [TopologicalSpace G] {X : TopRep R G}

/-- Smoothness is inherited by the representation on an invariant submodule. -/
theorem IsSmoothDiscrete.subrepresentation (hX : IsSmoothDiscrete R X)
    (W : Submodule R X.V) (hW : ∀ g x, x ∈ W → X.ρ g x ∈ W) :
    IsSmoothDiscrete R (TopRep.subrepresentation X W hW) :=
  hX.of_injective (TopRep.subrepresentationι X W hW)
    (TopRep.subrepresentationι_injective X W hW)

/-- The quotient of a topological representation by an open invariant submodule is smooth discrete
once every orbit map `g ↦ X.ρ g x` is continuous: the quotient is discrete, and the stabilizer of
the class of `x` is the preimage of the open submodule under `g ↦ X.ρ g x - x`. The ambient
representation need not be discrete; for instance `V/T` is smooth discrete for an open invariant
lattice `T` in a continuous `p`-adic representation `V`. -/
theorem _root_.TopRep.isSmoothDiscrete_quotient_of_isOpen (X : TopRep R G) (W : Submodule R X.V)
    (hW : ∀ g x, x ∈ W → X.ρ g x ∈ W) (hWo : IsOpen (W : Set X.V))
    (hρ : ∀ x : X.V, Continuous fun g : G ↦ X.ρ g x) :
    IsSmoothDiscrete R (TopRep.quotient X W hW) := by
  refine ⟨TopRep.discreteTopology_quotient X W hW hWo, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := W.mkQ_surjective y
  have h : {g : G | (TopRep.quotient X W hW).ρ g (W.mkQ x) = W.mkQ x} =
      (fun g ↦ X.ρ g x - x) ⁻¹' W := by
    ext g
    simp [ContRepresentation.quotient_apply_mk, Submodule.Quotient.eq]
  rw [h]
  exact hWo.preimage ((hρ x).sub continuous_const)

/-- The quotient of a topological representation by an open invariant submodule, as a smooth
discrete representation, when every orbit map `g ↦ X.ρ g x` is continuous. -/
abbrev _root_.TopRep.quotientSmoothDiscrete (X : TopRep R G) (W : Submodule R X.V)
    (hW : ∀ g x, x ∈ W → X.ρ g x ∈ W) (hWo : IsOpen (W : Set X.V))
    (hρ : ∀ x : X.V, Continuous fun g : G ↦ X.ρ g x) : SmoothDiscreteTopRep R G :=
  ⟨TopRep.quotient X W hW, X.isSmoothDiscrete_quotient_of_isOpen W hW hWo hρ⟩

/-- Over a group with separately continuous multiplication, the quotient of a smooth discrete
representation by an invariant submodule is smooth discrete with its quotient topology. -/
theorem IsSmoothDiscrete.quotient {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {X : TopRep R G}
    (hX : IsSmoothDiscrete R X) (W : Submodule R X.V)
    (hW : ∀ g x, x ∈ W → X.ρ g x ∈ W) :
    IsSmoothDiscrete R (TopRep.quotient X W hW) := by
  have : DiscreteTopology X.V := hX.discreteTopology
  have : DiscreteTopology (X.V ⧸ W) :=
    QuotientAddGroup.discreteTopology (N := W.toAddSubgroup) (isOpen_discrete _)
  exact .of_surjective (TopRep.quotientπ X W hW) (TopRep.quotientπ_surjective X W hW)
    hX.stabilizer_isOpen

end TauCeti
