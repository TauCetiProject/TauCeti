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
public import Mathlib.Topology.Instances.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# The action of a unitary representation on `ℂⁿ`

Let `G` be a topological monoid and `ρ : G →ₜ* U(n)` a continuous homomorphism into the unitary
matrices. The rows and columns are indexed by an arbitrary finite type `ι`, for instance `Fin n`,
and `ℂⁿ` stands for `ι → ℂ`. Then `G` acts on `ℂⁿ` by `g • z = ρ g *ᵥ z`, continuously and
commuting with complex scalars. The action depends on `ρ`, so it is explicit data rather than an
instance.

## Main definitions

* `ContinuousMonoidHom.distribMulActionUnitary ρ`: the action of `G` on `ℂⁿ` by the unitary
  matrices `ρ g`. It is not an instance.

## Main results

* `ContinuousMonoidHom.distribMulActionUnitary_smul`: `g` acts on `ℂⁿ` by the matrix `ρ g`.
* `ContinuousMonoidHom.smulCommClass_distribMulActionUnitary`: the action commutes with complex
  scalars.
* `ContinuousMonoidHom.continuousSMul_distribMulActionUnitary`: the action is jointly continuous.
-/

public section

noncomputable section

open scoped Matrix

namespace ContinuousMonoidHom

variable {G : Type*} [Monoid G] [TopologicalSpace G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (ρ : G →ₜ* Matrix.unitaryGroup ι ℂ)

/-- The action of `G` on `ℂⁿ` through a continuous homomorphism `ρ : G →ₜ* U(n)` into the unitary
matrices, in which `g` acts by the matrix `ρ g`
(`ContinuousMonoidHom.distribMulActionUnitary_smul`). `G` may be any topological monoid. It is
explicit data, not an instance: `ℂⁿ` has one such action for every `ρ`, and some groups already act
on `ℂⁿ` in Mathlib.

For a group with such an action, such as `Circle`, which acts by scalars, `•` means Mathlib's
action, even where this one is installed locally, and so does
`TauCeti.AssociatedBundle G P (ι → ℂ)`, which does not mention `ρ`; only a search for
`DistribMulAction` itself then finds this one, so the two can be mixed. So statements about a
particular group should use `distribMulActionUnitary_smul` and `TauCeti.UnitaryAssociatedBundle`,
which name `ρ`. See library note [reducible non-instances]. -/
abbrev distribMulActionUnitary : DistribMulAction G (ι → ℂ) :=
  DistribMulAction.compHom (ι → ℂ) (ρ : G →* Matrix.unitaryGroup ι ℂ)

/-- In the action of `G` on `ℂⁿ` through `ρ`, the element `g` acts by the matrix `ρ g`. The action
is named in the statement, which therefore says the same for every group `G`. -/
@[simp]
theorem distribMulActionUnitary_smul (g : G) (z : ι → ℂ) :
    letI := ρ.distribMulActionUnitary
    g • z = (ρ g : Matrix ι ι ℂ) *ᵥ z :=
  (rfl)

-- The next instances are propositions about the action `ρ.distribMulActionUnitary`, which their
-- types name; they provide no action.
instance smulCommClass_distribMulActionUnitary :
    letI := ρ.distribMulActionUnitary; SMulCommClass G ℂ (ι → ℂ) :=
  letI := ρ.distribMulActionUnitary
  ⟨fun g c z ↦ by simp only [ρ.distribMulActionUnitary_smul, Matrix.mulVec_smul]⟩

instance continuousSMul_distribMulActionUnitary :
    letI := ρ.distribMulActionUnitary; ContinuousSMul G (ι → ℂ) :=
  MulAction.continuousSMul_compHom (map_continuous ρ)

end ContinuousMonoidHom
