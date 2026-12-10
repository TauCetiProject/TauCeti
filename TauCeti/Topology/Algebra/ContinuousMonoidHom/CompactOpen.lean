/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.CompactOpen
public import TauCeti.Topology.CompactOpen

/-!
# The compact-open topology on continuous homomorphisms

Mathlib's `ContinuousMonoidHom.compLeft E f` and `ContinuousMonoidHom.compRight A f` bundle
precomposition `g ↦ g.comp f` and postcomposition `g ↦ f.comp g` as continuous homomorphisms
between spaces of continuous homomorphisms, but carry no evaluation lemmas. This file records
them, together with their additive versions.

It also records that the continuous homomorphisms from a compact monoid to a discrete one form a
discrete space (`ContinuousMonoidHom.discreteTopology`), since their topology is induced from the
discrete space `C(A, B)` (`ContinuousMap.discreteTopology`). The continuous dual of a profinite
abelian group with coefficients in a discrete group is therefore discrete.
-/

public section

namespace ContinuousMonoidHom

variable {A B E : Type*} [Monoid A] [Monoid B] [CommGroup E]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E] [IsTopologicalGroup E]

/-- `ContinuousMonoidHom.compLeft E f` sends `g` to `g.comp f`. -/
@[to_additive (attr := simp)
/-- `ContinuousAddMonoidHom.compLeft E f` sends `g` to `g.comp f`. -/]
theorem compLeft_apply (f : A →ₜ* B) (g : B →ₜ* E) : compLeft E f g = g.comp f :=
  rfl

/-- `ContinuousMonoidHom.compRight A f` sends `g` to `f.comp g`. -/
@[to_additive (attr := simp)
/-- `ContinuousAddMonoidHom.compRight A f` sends `g` to `f.comp g`. -/]
theorem compRight_apply {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]
    (f : C →ₜ* E) (g : A →ₜ* C) : compRight A f g = f.comp g :=
  rfl

/-- The compact-open topology on the continuous homomorphisms from a compact monoid to a discrete
monoid is discrete: it is induced from the discrete space `C(A, B)`. -/
@[to_additive
/-- The compact-open topology on the continuous additive homomorphisms from a compact additive
monoid to a discrete additive monoid is discrete: it is induced from the discrete space
`C(A, B)`. -/]
instance discreteTopology [CompactSpace A] [DiscreteTopology B] : DiscreteTopology (A →ₜ* B) :=
  (isEmbedding_toContinuousMap A B).discreteTopology

end ContinuousMonoidHom
