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

/-!
# Representations of a gerb with commutative band

The quotient of the extension acts on the coefficient field. Pulling back this action
determines the scalar action relative to which the module action is semilinear.
The weight decomposition is part of the data because the points of the band need
not separate the weights.
-/

public section

open TauCeti

namespace GroupExtension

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

variable {S} {rho : Representation ℤ (K ≃ₐ[F] K) X}

open scoped Classical in
/-- Acting by an extension element preserves and reflects membership in the
corresponding weight spaces. -/
@[simp]
theorem GerbRep.smul_mem_iff (V : GerbRep S rho) (a : E) (x : X) (v : V.toEquivariant) :
    a • v ∈ V.grading.piece (rho (S.rightHom a) x) ↔ v ∈ V.grading.piece x := by
  refine ⟨fun h ↦ ?_, V.smul_mem a x v⟩
  simpa only [inv_smul_smul, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
    map_one, one_apply_eq_self] using V.smul_mem a⁻¹ _ _ h

end GroupExtension
