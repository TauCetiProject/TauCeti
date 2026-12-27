/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.Galois
public import TauCeti.RingTheory.MilnorK.Transfer.Tower

/-!
# The transfer on Milnor K-theory of a Galois extension

Let `E / F` be a finite Galois extension of fields with group `G`. The group `G` acts on `K_nᴹ(E)`
by functoriality (`TauCeti.MilnorK.degreeRepresentation`). For a list `l` that generates `E / F`,
the tower transfer `N_l : K_nᴹ(E) → K_nᴹ(F)` (`TauCeti.MilnorK.towerTransfer`) and the restriction
`res : K_nᴹ(F) → K_nᴹ(E)` satisfy

`N_l ∘ res = |G|` and `res ∘ N_l = Σ_{σ ∈ G} σ`.

These are the two identities behind Galois descent for Milnor K-groups up to torsion killed by
`|G|`. The first is `TauCeti.MilnorK.towerTransfer_degreeMap_algebraMap`, which holds for every
finite extension with the degree in place of `|G|`; the second is proved here, and its right-hand
side does not involve `l`.

## Main results

* `TauCeti.MilnorK.degreeMap_algebraMap_comp_towerTransfer`: `res ∘ N_l = Σ_σ σ`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Exercise IV.6.13, for the same identities in Quillen K-theory.
-/

public section

open IntermediateField

universe u

namespace TauCeti.MilnorK

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  {l : List E}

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
