/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.EquivariantModuleCat.Basic
public import TauCeti.Algebra.Module.GradedModule.Internal
public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Algebra.Algebra.Equiv

/-!
# Representations of a gerb with commutative band

The quotient of the extension acts on the coefficient field. Pulling that action back
gives the semilinear action of the extension. The weight decomposition is part of the
data because the points of the band need not separate the weights.
-/

public section

namespace TauCeti

universe f k x e v
variable {F : Type f} {K : Type k} {X : Type x} {E : Type e}
    [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    (S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K))

/-- Equivariant modules for the scalar action through the quotient of the extension. -/
abbrev GerbModule :=
  letI := MulSemiringAction.compHom K S.rightHom
  EquivariantModuleCat.{v} K E

open scoped Classical in
/-- A finite-dimensional semilinear representation with compatible band weights. -/
structure GerbRep (rho : Representation ℤ (K ≃ₐ[F] K) X) where
  /-- The module with its semilinear action. -/
  toEquivariant : GerbModule.{f, k, x, e, v} S
  /-- The underlying vector space is finite-dimensional. -/
  finite : Module.Finite K toEquivariant
  /-- The internal decomposition into weight spaces. -/
  grading : InternalGrading K toEquivariant X
  /-- The band acts on each piece by the corresponding character. -/
  inl_smul : ∀ x d, ∀ v ∈ grading.piece x, S.inl d • v = (d (.ofAdd x) : K) • v
  /-- The extension transports weight spaces along the action on weights. -/
  smul_mem : ∀ e x, ∀ v ∈ grading.piece x, e • v ∈ grading.piece (rho (S.rightHom e) x)

/-- An element over a field automorphism acts semilinearly for that automorphism. -/
theorem GerbModule.smul_smul (V : GerbModule S) (e : E) (c : K) (v : V) :
    e • (c • v) = S.rightHom e c • (e • v) := by
  let _ := MulSemiringAction.compHom K S.rightHom
  exact smul_distrib_smul e c v

end TauCeti
