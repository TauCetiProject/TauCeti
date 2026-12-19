/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

/-!
# Permutation representations on finite-dimensional `ℓ²`

A homomorphism `φ : Γ →* Equiv.Perm X` to the permutations of a finite type `X` gives the
continuous representation `ContRepresentation.ofPerm 𝕜 φ` of `Γ` on `EuclideanSpace 𝕜 X`, in
which `g` sends a vector `v` to `x ↦ v ((φ g)⁻¹ x)`. Each action map permutes the coordinates, so
the representation is unitary.

## Main declarations

* `ContRepresentation.ofPerm`: the permutation representation on `EuclideanSpace 𝕜 X`.
* `ContRepresentation.ofPerm_apply`: its action on coordinates.
* `ContRepresentation.isUnitary_ofPerm`: it is unitary.
-/

public section

namespace ContRepresentation

variable {𝕜 Γ X : Type*} [RCLike 𝕜] [Group Γ] [Fintype X]

variable (𝕜) in
/-- The permutation representation of `Γ` on `EuclideanSpace 𝕜 X` given by a homomorphism
`φ : Γ →* Equiv.Perm X`: the element `g` sends `v` to `x ↦ v ((φ g)⁻¹ x)`. -/
noncomputable def ofPerm (φ : Γ →* Equiv.Perm X) :
    ContRepresentation 𝕜 Γ (EuclideanSpace 𝕜 X) :=
  .ofMonoidHom
    { toFun g := (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (φ g)).toContinuousLinearEquiv
      map_one' := by ext v x; simp [Equiv.Perm.one_def]
      map_mul' g h := by ext v x; simp [Equiv.Perm.mul_def] }

/-- The permutation representation acts on coordinates through the inverse permutation. -/
@[simp]
theorem ofPerm_apply (φ : Γ →* Equiv.Perm X) (g : Γ) (v : EuclideanSpace 𝕜 X) (x : X) :
    ofPerm 𝕜 φ g v x = v ((φ g).symm x) :=
  (rfl)

/-- The permutation representation is unitary: its action maps permute the coordinates. -/
theorem isUnitary_ofPerm (φ : Γ →* Equiv.Perm X) : (ofPerm 𝕜 φ).IsUnitary :=
  (isUnitary_iff_norm_map _).2 fun g v ↦
    (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (φ g)).norm_map v

end ContRepresentation
