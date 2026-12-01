/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.FDRep.Basic

/-!
# Tensor products of one-dimensional representations

The one-dimensional representations `FDRep.ofLinearCharacter χ` multiply like their characters:
`χ ⊗ ψ ≅ χψ` along the multiplication `k ⊗ k ≃ k`, and the trivial character is the monoidal
unit.  So a character whose square is trivial, such as the sign of a permutation, gives an object
`L` of `FDRep k G` with `L ⊗ L ≅ 𝟙_ (FDRep k G)`, and more generally a character `χ` and its
inverse give mutually inverse lines, so tensoring with `L` is then an autoequivalence
(`CategoryTheory.MonoidalCategory.tensorRightEquivalenceOfIso`).

## Main definitions

* `FDRep.ofTensorOfIso`: `χ ⊗ ψ ≅ χψ` on the unbundled lines, along `k ⊗ k ≃ k`.
* `FDRep.ofLinearCharacterTensorIso`: `χ ⊗ ψ ≅ χψ`.
* `FDRep.ofLinearCharacterTensorIsoOfMulEqOne`: `χ ⊗ ψ ≅ 𝟙_ (FDRep k G)` when `χψ = 1`.

## Main results

* `FDRep.ofLinearCharacter_one`: the trivial character is the monoidal unit.
-/

public section

namespace FDRep

open CategoryTheory MonoidalCategory

variable {k : Type u} {G : Type v} [CommRing k] [Monoid G]

/-- **The multiplication `k ⊗ k ≃ k` intertwines `χ ⊗ ψ` with `χψ`**, on the unbundled lines
`FDRep.of (Representation.ofLinearCharacter χ)`: the bundled form of
`Representation.ofLinearCharacterTprodEquiv`. -/
noncomputable def ofTensorOfIso (χ ψ : G →* kˣ) :
    FDRep.of (Representation.ofLinearCharacter χ) ⊗ FDRep.of (Representation.ofLinearCharacter ψ) ≅
      FDRep.of (Representation.ofLinearCharacter (χ * ψ)) :=
  Action.mkIso (TensorProduct.lid k k).toFGModuleCatIso fun g =>
    FGModuleCat.hom_ext <| by
      have hlid : ∀ y, TensorProduct.lid k k y = Representation.ofLinearCharacterTprodEquiv χ ψ y :=
        fun y => by induction y using TensorProduct.inductionOn <;> simp_all
      have h : ∀ x : (FDRep.of (Representation.ofLinearCharacter χ) ⊗
          FDRep.of (Representation.ofLinearCharacter ψ) : FDRep k G),
          TensorProduct.lid k k ((FDRep.of (Representation.ofLinearCharacter χ) ⊗
            FDRep.of (Representation.ofLinearCharacter ψ)).ρ g x) =
          (FDRep.of (Representation.ofLinearCharacter (χ * ψ))).ρ g (TensorProduct.lid k k x) := by
        intro x
        rw [tensor_ρ, of_ρ', of_ρ', ← Representation.tprod_apply, hlid, hlid]
        exact Representation.IntertwiningMap.isIntertwining _ _
          (Representation.ofLinearCharacterTprodEquiv χ ψ).toIntertwiningMap g x
      simpa using LinearMap.ext h

/-- The linear equivalence underlying `FDRep.ofTensorOfIso` is the multiplication
`TensorProduct.lid k k`. -/
@[simp]
theorem isoToLinearEquiv_ofTensorOfIso (χ ψ : G →* kˣ) :
    isoToLinearEquiv (ofTensorOfIso χ ψ) = TensorProduct.lid k k :=
  (rfl)

-- Not `@[simp]`: `simp` rewrites the carrier in the left-hand side, so it would violate `simpNF`.
/-- `FDRep.ofTensorOfIso` multiplies the two coordinates of a pure tensor. -/
theorem ofTensorOfIso_hom_hom_hom_hom_tmul (χ ψ : G →* kˣ) (x y : k) :
    (ofTensorOfIso χ ψ).hom.hom.hom.hom (x ⊗ₜ y) = x * y :=
  (rfl)

/-- **The tensor product of two one-dimensional representations is the representation of the
product character**, along the multiplication `TensorProduct.lid k k : k ⊗ k ≃ k`. -/
noncomputable def ofLinearCharacterTensorIso (χ ψ : G →* kˣ) :
    ofLinearCharacter χ ⊗ ofLinearCharacter ψ ≅ ofLinearCharacter (χ * ψ) :=
  (eqToIso (ofLinearCharacter_def χ) ⊗ᵢ eqToIso (ofLinearCharacter_def ψ)) ≪≫
    ofTensorOfIso χ ψ ≪≫ eqToIso (ofLinearCharacter_def (χ * ψ)).symm

/-- `FDRep.ofLinearCharacterTensorIso` is `FDRep.ofTensorOfIso`, read through
`FDRep.ofLinearCharacter_def`. -/
theorem ofLinearCharacterTensorIso_def (χ ψ : G →* kˣ) :
    ofLinearCharacterTensorIso χ ψ =
      (eqToIso (ofLinearCharacter_def χ) ⊗ᵢ eqToIso (ofLinearCharacter_def ψ)) ≪≫
        ofTensorOfIso χ ψ ≪≫ eqToIso (ofLinearCharacter_def (χ * ψ)).symm :=
  (rfl)

/-- **The one-dimensional representation of the trivial character is the monoidal unit** of
`FDRep k G`; both are the line `k` with the trivial action. -/
theorem ofLinearCharacter_one : ofLinearCharacter (1 : G →* kˣ) = 𝟙_ (FDRep k G) := by
  rw [ofLinearCharacter_def, Representation.ofLinearCharacter_one]
  rfl

/-- **Two linear characters with trivial product give mutually inverse lines**:
`χ ⊗ ψ ≅ 𝟙_ (FDRep k G)` when `χ * ψ = 1`. -/
noncomputable def ofLinearCharacterTensorIsoOfMulEqOne {χ ψ : G →* kˣ} (h : χ * ψ = 1) :
    ofLinearCharacter χ ⊗ ofLinearCharacter ψ ≅ 𝟙_ (FDRep k G) :=
  ofLinearCharacterTensorIso χ ψ ≪≫ eqToIso (congrArg ofLinearCharacter h) ≪≫
    eqToIso ofLinearCharacter_one

/-- `FDRep.ofLinearCharacterTensorIsoOfMulEqOne` is `FDRep.ofLinearCharacterTensorIso` followed
by the equalities `ofLinearCharacter (χ * ψ) = ofLinearCharacter 1 = 𝟙_ (FDRep k G)`. -/
theorem ofLinearCharacterTensorIsoOfMulEqOne_def {χ ψ : G →* kˣ} (h : χ * ψ = 1) :
    ofLinearCharacterTensorIsoOfMulEqOne h =
      ofLinearCharacterTensorIso χ ψ ≪≫ eqToIso (congrArg ofLinearCharacter h) ≪≫
        eqToIso ofLinearCharacter_one :=
  (rfl)

end FDRep
