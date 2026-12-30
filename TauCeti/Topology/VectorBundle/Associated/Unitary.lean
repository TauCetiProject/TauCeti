/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.VectorBundle.Associated.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# The complex vector bundle of a unitary representation

Let `P → B` be a principal `G`-bundle for a topological group `G`, and let `ρ : G →ₜ* U(n)` be a
continuous homomorphism into the unitary matrices. The group `G` acts on `ℂⁿ` through `ρ`, by
`g • z = ρ g *ᵥ z`; this is the action `ContinuousMonoidHom.distribMulActionUnitary ρ`, explicit
data rather than an instance, and the associated bundle

`P ×_ρ ℂⁿ = TauCeti.UnitaryAssociatedBundle P ρ`

is a complex vector bundle over `B` with model fibre `ℂⁿ`. Its fibres are given no norm and no inner
product here: the norm of `Fin n → ℂ` is the supremum norm, which unitary matrices do not preserve
in general, so it does not descend to the fibres.

## Main definitions

* `ContinuousMonoidHom.distribMulActionUnitary ρ`: the action of `G` on `ℂⁿ` by the unitary
  matrices `ρ g`. It is not an instance.
* `TauCeti.UnitaryAssociatedBundle P ρ`: the complex vector bundle `P ×_ρ ℂⁿ`.
* `TauCeti.UnitaryAssociatedBundle.mk ρ p z`: the class `[p, z]`.

## Main results

* `ContinuousMonoidHom.distribMulActionUnitary_smul`: `g` acts on `ℂⁿ` by the matrix `ρ g`.
* `TauCeti.UnitaryAssociatedBundle.mk_op_smul`: `[p · g, z] = [p, ρ g *ᵥ z]`.
-/

public section

noncomputable section

open Bundle MulOpposite
open scoped Matrix

namespace ContinuousMonoidHom

variable {G : Type*} [Group G] [TopologicalSpace G] {n : ℕ}
  (ρ : G →ₜ* Matrix.unitaryGroup (Fin n) ℂ)

/-- The action of `G` on `ℂⁿ` through a continuous homomorphism `ρ : G →ₜ* U(n)` into the unitary
matrices, in which `g` acts by the matrix `ρ g`
(`ContinuousMonoidHom.distribMulActionUnitary_smul`). It is explicit data, not an instance: `ℂⁿ` has
one such action for every `ρ`, and some groups already act on `ℂⁿ` in Mathlib.

For a group with such an action, such as `Circle`, which acts by scalars, instance search finds
Mathlib's action and not this one, even where this one is installed locally. For the same reason
`TauCeti.AssociatedBundle G P (Fin n → ℂ)`, which does not mention `ρ`, is there the bundle of
Mathlib's action. So statements should use `distribMulActionUnitary_smul` and
`TauCeti.UnitaryAssociatedBundle`, which name `ρ`, and not `•`. See library note
[reducible non-instances]. -/
abbrev distribMulActionUnitary : DistribMulAction G (Fin n → ℂ) :=
  DistribMulAction.compHom (Fin n → ℂ) (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)

/-- In the action of `G` on `ℂⁿ` through `ρ`, the element `g` acts by the matrix `ρ g`. The action
is named in the statement, which therefore says the same for every group `G`. -/
theorem distribMulActionUnitary_smul (g : G) (z : Fin n → ℂ) :
    ρ.distribMulActionUnitary.toSMul.smul g z = (ρ g : Matrix (Fin n) (Fin n) ℂ) *ᵥ z :=
  (rfl)

-- The next instances are propositions about the action `ρ.distribMulActionUnitary`, which their
-- types name; they provide no action.
instance smulCommClass_distribMulActionUnitary :
    letI := ρ.distribMulActionUnitary; SMulCommClass G ℂ (Fin n → ℂ) :=
  letI := ρ.distribMulActionUnitary
  ⟨fun g c z ↦ Matrix.mulVec_smul (ρ g : Matrix (Fin n) (Fin n) ℂ) c z⟩

instance continuousSMul_distribMulActionUnitary :
    letI := ρ.distribMulActionUnitary; ContinuousSMul G (Fin n → ℂ) :=
  MulAction.continuousSMul_compHom (map_continuous ρ)

end ContinuousMonoidHom

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {n : ℕ} (ρ : G →ₜ* Matrix.unitaryGroup (Fin n) ℂ)

/-- The **complex vector bundle of a unitary representation**: for a principal `G`-bundle `P → B`
and a continuous homomorphism `ρ : G →ₜ* U(n)`, the complex vector bundle `P ×_ρ ℂⁿ` associated to
`P` by the action `g • z = ρ g *ᵥ z` of `G` on `ℂⁿ`. The representation is an explicit argument, so
the action is that of `ρ` for every group `G`, the circle included. -/
abbrev UnitaryAssociatedBundle : B → Type :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle G P (Fin n → ℂ)

namespace UnitaryAssociatedBundle

-- The instances of associated bundles look for an action of `G` on `ℂⁿ` by instance search. These
-- take it from the representation instead.
instance instAddCommGroup (b : B) : AddCommGroup (UnitaryAssociatedBundle P ρ b) :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.instAddCommGroup b

instance instIsTopologicalAddGroup (b : B) :
    IsTopologicalAddGroup (UnitaryAssociatedBundle P ρ b) :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.instIsTopologicalAddGroup b

instance instModule (b : B) : Module ℂ (UnitaryAssociatedBundle P ρ b) :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.instModule b

instance instContinuousSMul (b : B) : ContinuousSMul ℂ (UnitaryAssociatedBundle P ρ b) :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.instContinuousSMul b

instance instVectorBundle : VectorBundle ℂ (Fin n → ℂ) (UnitaryAssociatedBundle P ρ) :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.instVectorBundle

variable {P}

/-- The class `[p, z]` in `P ×_ρ ℂⁿ` of a point `p` of `P` and `z : ℂⁿ`. -/
abbrev mk {b : B} (p : P b) (z : Fin n → ℂ) : UnitaryAssociatedBundle P ρ b :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.mk G p z

/-- `[p · g, z] = [p, ρ g *ᵥ z]` in the bundle of `ρ`. -/
theorem mk_op_smul {b : B} (p : P b) (g : G) (z : Fin n → ℂ) :
    mk ρ (op g • p) z = mk ρ p ((ρ g : Matrix (Fin n) (Fin n) ℂ) *ᵥ z) :=
  letI := ρ.distribMulActionUnitary
  AssociatedBundle.mk_smul p g z

end UnitaryAssociatedBundle

end TauCeti
