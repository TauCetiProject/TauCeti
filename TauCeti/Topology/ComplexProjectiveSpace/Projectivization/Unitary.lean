/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization

/-!
# The unitary actions on the two models of `CPⁿ`

The unitary group `U(n + 1)` acts on the sphere-quotient model `TauCeti.ComplexProjectiveSpace n`
by `A • [x] = [A x]` (`TauCeti.ComplexProjectiveSpace.smul_mk`), and on the projectivization
`ℙ ℂ (Fin (n + 1) → ℂ)` through the general linear group, by `A • [v] = [A v]` for the linear
automorphism `Matrix.UnitaryGroup.toGL A` of `ℂⁿ⁺¹`. The homeomorphism
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization` between the two models intertwines
these actions (`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_smul`,
`TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_symm_toGL_smul`): both send the class of
a vector to the class of its image under the matrix, the action of `Matrix.UnitaryGroup.toGL A` on
vectors being matrix multiplication (`Matrix.UnitaryGroup.toGL_smul`).
-/

public section

open Matrix
open scoped LinearAlgebra.Projectivization

namespace Matrix.UnitaryGroup

/-- A unitary matrix acts on vectors, through the general linear group, by matrix
multiplication. -/
theorem toGL_smul {ι α : Type*} [Fintype ι] [DecidableEq ι] [CommRing α] [StarRing α]
    (A : unitaryGroup ι α) (v : ι → α) : toGL A • v = (A : Matrix ι ι α) *ᵥ v :=
  (rfl)

end Matrix.UnitaryGroup

namespace TauCeti

namespace ComplexProjectiveSpace

variable {n : ℕ}

/-- **The identification of the two models of `CPⁿ` is `U(n + 1)`-equivariant**: it sends
`A • [x]` to the line `A • [x]`, the matrix `A` acting on the projectivization through the linear
automorphism `Matrix.UnitaryGroup.toGL A`. -/
theorem homeomorphProjectivization_smul (A : unitaryGroup (Fin (n + 1)) ℂ)
    (p : ComplexProjectiveSpace n) :
    homeomorphProjectivization n (A • p) =
      UnitaryGroup.toGL A • homeomorphProjectivization n p := by
  induction p using ComplexProjectiveSpace.inductionOn with | h x => ?_
  rw [smul_mk, homeomorphProjectivization_mk, homeomorphProjectivization_mk,
    Projectivization.smul_mk]
  congr 1
  rw [LinearIsometryEquiv.coe_smul_unitSphere, UnitaryGroup.toLinearIsometryEquiv_apply,
    WithLp.ofLp_toLp, UnitaryGroup.toGL_smul]

/-- The inverse identification `ℙ ℂ (Fin (n + 1) → ℂ) ≃ₜ CPⁿ` is `U(n + 1)`-equivariant. -/
theorem homeomorphProjectivization_symm_toGL_smul (A : unitaryGroup (Fin (n + 1)) ℂ)
    (q : ℙ ℂ (Fin (n + 1) → ℂ)) :
    (homeomorphProjectivization n).symm (UnitaryGroup.toGL A • q) =
      A • (homeomorphProjectivization n).symm q := by
  rw [Homeomorph.symm_apply_eq, homeomorphProjectivization_smul, Homeomorph.apply_symm_apply]

end ComplexProjectiveSpace

end TauCeti
