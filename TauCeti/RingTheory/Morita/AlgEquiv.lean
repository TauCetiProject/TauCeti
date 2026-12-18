/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Morita.Basic

/-!
# Transport of Morita equivalence along algebra isomorphisms

Two algebras in different universes can be replaced by isomorphic copies in a common
universe. This lets one apply Morita criteria that require both algebras in the same universe.
-/

public section

open scoped ModuleCat.Algebra

universe u v

/-- Replacing each algebra by an isomorphic copy in the common module universe preserves
and reflects Morita equivalence over the base semiring. -/
theorem AlgEquiv.isMoritaEquivalent_iff {R : Type*} [CommSemiring R]
    {A : Type u} {B : Type v} {A' B' : Type (max u v)}
    [Ring A] [Ring B] [Ring A'] [Ring B']
    [Algebra R A] [Algebra R B] [Algebra R A'] [Algebra R B']
    (a : A' ≃ₐ[R] A) (b : B' ≃ₐ[R] B) :
    IsMoritaEquivalent R A' B' ↔ IsMoritaEquivalent R A B := by
  -- MoritaEquivalence.trans requires the rings to be in one universe. The underlying
  -- equivalences of module categories already have the same module universe, `max u v`.
  constructor
  case' mp =>
    let F := MoritaEquivalence.ofAlgEquiv a.symm
    let G := MoritaEquivalence.ofAlgEquiv b
  case' mpr =>
    let F := MoritaEquivalence.ofAlgEquiv a
    let G := MoritaEquivalence.ofAlgEquiv b.symm
  all_goals
    intro h
    obtain ⟨e⟩ := h.cond
    exact ⟨⟨⟨F.eqv.trans (e.eqv.trans G.eqv), by
      simp only [CategoryTheory.Equivalence.trans_functor]
      infer_instance⟩⟩⟩
