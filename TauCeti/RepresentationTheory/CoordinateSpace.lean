/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RepresentationTheory.Intertwining

/-!
# Representations on coordinate spaces

A representation on a finite free module is equivalent to one on a coordinate space `Fin n → k`,
by transport along a basis. The representations of a monoid on the spaces `Fin n → k` form a type
in the universe of `k` and the monoid, so they serve to define sets of characters
(`TauCeti.irreducibleCharacters`) and to quantify over all finite-dimensional representations
without a choice of universe; the equivalence here is what shows that nothing is lost.

## Main results

* `Representation.exists_nonempty_equiv_pi_finrank`: every representation on a finite free module
  is equivalent to a representation on `Fin (finrank k V) → k`.
-/

public section

open Module

/-- **Every representation on a finite free module is equivalent to one on a coordinate space.** -/
theorem Representation.exists_nonempty_equiv_pi_finrank {k G V : Type*} [CommSemiring k]
    [StrongRankCondition k] [Monoid G] [AddCommMonoid V] [Module k V] [Module.Free k V]
    [Module.Finite k V] (σ : Representation k G V) :
    ∃ ρ : Representation k G (Fin (finrank k V) → k), Nonempty (σ.Equiv ρ) :=
  let e := (finBasis k V).equivFun
  ⟨(e.conjAlgEquiv k : Module.End k V →* _).comp σ, ⟨.mk e fun g ↦ LinearMap.ext fun v ↦ by simp⟩⟩
