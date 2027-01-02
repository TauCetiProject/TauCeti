/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.RingTheory.Flat.Hom

/-!
# Torsion in a flat tensor product

Let `I` be a finitely generated ideal of a commutative ring `R`, `P` a flat `R`-module and `N` an
`R`-module. The elements of `P ⊗[R] N` killed by `I` are exactly the image of `P ⊗[R] N[I]`, where
`N[I]` is the submodule of `N` killed by `I`
(`LinearMap.range_lTensor_subtype_torsionBySet`). Since `P` is flat, the map
`P ⊗[R] N[I] → P ⊗[R] N` is injective, so this identifies `P ⊗[R] N[I]` with `(P ⊗[R] N)[I]`.

This is the case `M = R ⧸ I` of the bijectivity of `P ⊗[R] Hom(M, N) → Hom(M, P ⊗[R] N)`
for a finitely presented module `M` (`TensorProduct.lTensorHomToHomLTensor_bijective`), since
`Hom(R ⧸ I, N) ≃ N[I]` (`Ideal.quotientLinearMapEquivTorsionBySet`).
-/

public section

open Submodule

open scoped TensorProduct

namespace LinearMap

variable {R : Type*} [CommRing R] (P N : Type*) [AddCommGroup P] [Module R P] [AddCommGroup N]
  [Module R N]

/-- **Torsion commutes with flat tensor products.** For a flat module `P` and a finitely generated
ideal `I`, the elements of `P ⊗[R] N` killed by `I` are the image of `P ⊗[R] N[I]`. -/
theorem range_lTensor_subtype_torsionBySet [Module.Flat R P] {I : Ideal R} (hI : I.FG) :
    range ((torsionBySet R N I).subtype.lTensor P) = torsionBySet R (P ⊗[R] N) I := by
  refine le_antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨t, rfl⟩
    refine (mem_torsionBySet_iff _ _).2 fun a ↦ ?_
    induction t with
    | tmul p y =>
      rw [lTensor_tmul, subtype_apply, ← TensorProduct.tmul_smul,
        (mem_torsionBySet_iff _ _).1 y.property a, TensorProduct.tmul_zero]
    | add s t hs ht => rw [map_add, smul_add, hs, ht, add_zero]
  · have : Module.FinitePresentation R (R ⧸ I) :=
      Module.finitePresentation_of_surjective I.mkQ I.mkQ_surjective (by rwa [ker_mkQ])
    -- The map `R ⧸ I → P ⊗ N` sending `1` to `z` comes from `P ⊗ Hom(R ⧸ I, N)`.
    obtain ⟨t, ht⟩ := (TensorProduct.lTensorHomToHomLTensor_bijective (R ⧸ I) P N).2
      ((I.quotientLinearMapEquivTorsionBySet (P ⊗[R] N)).symm ⟨z, hz⟩)
    refine ⟨(I.quotientLinearMapEquivTorsionBySet N).toLinearMap.lTensor P t, ?_⟩
    have key : ∀ t : P ⊗[R] ((R ⧸ I) →ₗ[R] N),
        (torsionBySet R N I).subtype.lTensor P
            ((I.quotientLinearMapEquivTorsionBySet N).toLinearMap.lTensor P t) =
          TensorProduct.lTensorHomToHomLTensor (RingHom.id R) (R ⧸ I) P N t 1 := by
      intro t
      induction t with
      | tmul p f => simp
      | add s t hs ht => simp [hs, ht]
    rw [key, ht, ← map_one (Ideal.Quotient.mk I),
      Ideal.quotientLinearMapEquivTorsionBySet_symm_apply_mk, one_smul]

end LinearMap
