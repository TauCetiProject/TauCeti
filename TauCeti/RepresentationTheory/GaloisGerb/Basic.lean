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
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.Algebra.Module.LinearMap.CompHom

/-!
# Representations of a gerb with commutative band

The quotient of the extension acts on the coefficient field. Pulling back this action
determines the scalar action relative to which the module action is semilinear.
The weight decomposition is part of the data because the points of the band need
not separate the weights.

For any gerb module, `GroupExtension.GerbModule.inlEnd`
gives the linear action of a band element and `GroupExtension.GerbModule.inlEnd_apply`
evaluates it on vectors.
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

namespace GerbModule

variable {S}

/-- The action of a band element on a gerb module is linear over the coefficient field. -/
noncomputable def inlEnd (M : GerbModule S) (d : Multiplicative X →* Kˣ) : Module.End K M :=
  let _ := MulSemiringAction.compHom K S.rightHom
  (TauCeti.DistribMulAction.toSemilinearMap K M (S.inl d)).toLinearMapOfCompHom fun a w ↦ by
    rw [MulSemiringAction.toRingHom_apply, MulAction.compHom_smul_def, S.rightHom_inl,
      one_smul]

/-- Evaluate the endomorphism attached to a band element. -/
@[simp] theorem inlEnd_apply (M : GerbModule S) (d : Multiplicative X →* Kˣ) (v : M) :
    inlEnd M d v = S.inl d • v := by
  let _ := MulSemiringAction.compHom K S.rightHom
  simp only [inlEnd, LinearMap.coe_toLinearMapOfCompHom,
    TauCeti.DistribMulAction.toSemilinearMap_apply]

end GerbModule

variable [DecidableEq X]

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

attribute [instance] GerbRep.finite

variable {S} {rho : Representation ℤ (K ≃ₐ[F] K) X}

/-- Acting by an extension element preserves and reflects membership in the
corresponding weight spaces. -/
@[simp]
theorem GerbRep.smul_mem_iff (V : GerbRep S rho) (a : E) (x : X) (v : V.toEquivariant) :
    a • v ∈ V.grading.piece (rho (S.rightHom a) x) ↔ v ∈ V.grading.piece x := by
  refine ⟨fun h ↦ ?_, V.smul_mem a x v⟩
  simpa only [inv_smul_smul, map_inv, Representation.inv_self_apply] using V.smul_mem a⁻¹ _ _ h

end GroupExtension
