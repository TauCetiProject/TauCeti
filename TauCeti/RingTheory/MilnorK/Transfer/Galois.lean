/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RingTheory.MilnorK.Transfer.Tower

/-!
# The Galois action on Milnor K-theory and the transfer

Let `E / F` be a finite Galois extension of fields with group `G`. The group `G` acts on `K_nᴹ(E)`
by functoriality, and the restriction `res : K_nᴹ(F) → K_nᴹ(E)` has invariant values. For a list
`l` that generates `E / F`, the tower transfer `N_l : K_nᴹ(E) → K_nᴹ(F)`
(`TauCeti.MilnorK.towerTransfer`) satisfies

`N_l ∘ res = |G|` and `res ∘ N_l = Σ_{σ ∈ G} σ`.

These are the two identities behind Galois descent for Milnor K-groups up to torsion killed by
`|G|`. The second does not involve `l`.

## Main definitions

* `TauCeti.MilnorK.degreeRepresentation F E n`: the action of `E ≃ₐ[F] E` on `K_nᴹ(E)`, for an
  algebra `E` over a commutative semiring `F`.

## Main results

* `TauCeti.MilnorK.degreeMap_algEquiv_degreeMap_algebraMap`: the image of `K_nᴹ(F)` is fixed.
* `TauCeti.MilnorK.towerTransfer_comp_degreeMap_algebraMap`: `N_l ∘ res = |G|`.
* `TauCeti.MilnorK.degreeMap_algebraMap_comp_towerTransfer`: `res ∘ N_l = Σ_σ σ`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Exercise IV.6.13, for the same identities in Quillen K-theory.
-/

public section

open IntermediateField Module

universe u

namespace TauCeti.MilnorK

section Action

variable (F E : Type*) [CommSemiring F] [CommRing E] [Algebra F E]

/-- **The action of the automorphisms of `E / F` on `K_nᴹ(E)`** by functoriality, as a
representation over `ℤ`. -/
noncomputable def degreeRepresentation (n : ℕ) : Representation ℤ (E ≃ₐ[F] E) (degree E n) where
  toFun σ := degreeMap (σ : E →+* E) n
  map_one' := degreeMap_id E n
  map_mul' σ τ := degreeMap_comp (σ : E →+* E) (τ : E →+* E) n

variable {F E}

/-- An automorphism acts on `K_nᴹ(E)` by functoriality. -/
@[simp]
theorem degreeRepresentation_apply {n : ℕ} (σ : E ≃ₐ[F] E) (x : degree E n) :
    degreeRepresentation F E n σ x = degreeMap (σ : E →+* E) n x :=
  (rfl)

/-- **The image of `K_nᴹ(F)` in `K_nᴹ(E)` is fixed** by the automorphisms of `E / F`. -/
theorem degreeMap_algEquiv_degreeMap_algebraMap {F : Type*} [CommRing F] [Algebra F E] {n : ℕ}
    (σ : E ≃ₐ[F] E) (x : degree F n) :
    degreeMap (σ : E →+* E) n (degreeMap (algebraMap F E) n x) =
      degreeMap (algebraMap F E) n x := by
  rw [degreeMap_degreeMap]
  exact congrArg (degreeMap · n x) (RingHom.ext σ.commutes)

end Action

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  {l : List E}

/-- **Restriction followed by transfer**: `N_l ∘ res = |G|`, for a finite Galois extension with
group `G`. -/
theorem towerTransfer_comp_degreeMap_algebraMap (h : adjoin F {b | b ∈ l} = ⊤) (n : ℕ) :
    towerTransfer h n ∘ₗ degreeMap (algebraMap F E) n = Nat.card (E ≃ₐ[F] E) • LinearMap.id := by
  ext x : 1
  rw [LinearMap.comp_apply, towerTransfer_degreeMap_algebraMap, IsGalois.card_aut_eq_finrank,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- **Transfer followed by restriction**: `res ∘ N_l = Σ_σ σ`, the sum over the group of a finite
Galois extension. -/
theorem degreeMap_algebraMap_comp_towerTransfer (h : adjoin F {b | b ∈ l} = ⊤) (n : ℕ) :
    degreeMap (algebraMap F E) n ∘ₗ towerTransfer h n = (degreeRepresentation F E n).norm := by
  ext x : 1
  rw [LinearMap.comp_apply, degreeMap_algebraMap_towerTransfer_of_splits h
    (fun y ↦ Normal.splits inferInstance y), Algebra.IsSeparable.finInsepDegree_eq, one_smul,
    Representation.norm, LinearMap.sum_apply, ← (algEquivEquivAlgHom F E).toEquiv.sum_comp]
  -- `algEquivEquivAlgHom` does not change the underlying ring homomorphism.
  exact Finset.sum_congr rfl fun σ _ ↦ (degreeRepresentation_apply σ x).symm

end TauCeti.MilnorK
