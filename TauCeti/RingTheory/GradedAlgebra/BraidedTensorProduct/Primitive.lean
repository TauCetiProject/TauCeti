/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Augmentation
public import TauCeti.RingTheory.GradedAlgebra.BraidedTensorProduct.Grading

/-!
# Braided coproduct identities

A graded coproduct that is primitive on algebra generators is coassociative. A degree-zero
augmentation that kills the generators satisfies both counit identities for this coproduct.
Braided coassociativity gives coassociativity on the underlying tensor products.
-/

public section

open scoped TensorProduct

namespace TauCeti.BraidedTensorProduct

variable {R G A I : Type*} [CommSemiring R] [AddCommMonoid G] [DecidableEq G]
variable [Semiring A] [Algebra R A]
variable {𝒜 : G → Submodule R A} [GradedAlgebra 𝒜] {χ : AddChar G (AddChar G R)}

/-- A graded map `ρ : H → H ⊗_χ A` that is braided coassociative with respect to a graded map
`Δ : A → A ⊗_χ A` is coassociative on the underlying tensor products. The case `ρ = Δ` is the
coassociativity of a braided coproduct. -/
theorem coassoc_toTensorProduct_of_coassoc {H : Type*} [Semiring H] [Algebra R H]
    {ℋ : G → Submodule R H} [GradedAlgebra ℋ] {ρ : ℋ →ₐᵍ[R] grading ℋ 𝒜 χ}
    {Δ : 𝒜 →ₐᵍ[R] grading 𝒜 𝒜 χ}
    (hρ : ((assocGraded ℋ 𝒜 𝒜 χ).comp (mapGraded χ ρ (.id R 𝒜))).comp ρ =
      (mapGraded χ (.id R ℋ) Δ).comp ρ) (x : H) :
    TensorProduct.assoc R H A A
        (((ofLinearEquiv ℋ 𝒜 χ).symm.toLinearMap ∘ₗ ρ.toAlgHom.toLinearMap).rTensor A
          (ρ x).toTensorProduct) =
      ((ofLinearEquiv 𝒜 𝒜 χ).symm.toLinearMap ∘ₗ Δ.toAlgHom.toLinearMap).lTensor H
        (ρ x).toTensorProduct := by
  have h := congrArg (fun z => ((ofLinearEquiv 𝒜 𝒜 χ).lTensor H).symm z.toTensorProduct)
    (DFunLike.congr_fun hρ x)
  simp only [GradedAlgHom.comp_apply, toTensorProduct_assocGraded, LinearEquiv.symm_apply_apply,
    toTensorProduct_mapGraded, GradedAlgHom.id_toAlgHom, AlgHom.toLinearMap_id,
    ← LinearMap.rTensor_def, ← LinearMap.lTensor_def] at h
  rw [LinearMap.rTensor_comp_apply, LinearMap.lTensor_comp_apply]
  exact h

variable {e : I → A} (hgen : Algebra.adjoin R (Set.range e) = ⊤)
variable {C : 𝒜 →ₐᵍ[R] grading 𝒜 𝒜 χ}
variable (hC : ∀ i, C (e i) = tmul 𝒜 𝒜 χ (e i) 1 + tmul 𝒜 𝒜 χ 1 (e i))
include hgen hC

/-- A graded coproduct that is primitive on the generators is coassociative. -/
theorem coassoc_of_primitive :
    ((assocGraded 𝒜 𝒜 𝒜 χ).comp (mapGraded χ C (.id R 𝒜))).comp C =
      (mapGraded χ (.id R 𝒜) C).comp C := by
  apply GradedAlgHom.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top hgen
  rintro _ ⟨i, rfl⟩
  simp [GradedAlgHom.coe_toAlgHom, hC, assocGraded_tmul_one, assocGraded_one_tmul, add_assoc]

variable {ε : A →ₐ[R] R} (hε : ∀ ⦃i a⦄, i ≠ 0 → a ∈ 𝒜 i → ε a = 0)
variable (he : ∀ i, ε (e i) = 0)
include he

/-- An augmentation killing the primitive generators is a left counit. -/
theorem augmentLeft_comp_eq_id_of_primitive :
    (augmentLeft 𝒜 𝒜 χ ε hε).comp C.toAlgHom = AlgHom.id R A := by
  apply AlgHom.ext_of_adjoin_eq_top hgen
  rintro _ ⟨i, rfl⟩
  simp [GradedAlgHom.coe_toAlgHom, hC, he]

/-- An augmentation killing the primitive generators is a right counit. -/
theorem augmentRight_comp_eq_id_of_primitive :
    (augmentRight 𝒜 𝒜 χ ε hε).comp C.toAlgHom = AlgHom.id R A := by
  apply AlgHom.ext_of_adjoin_eq_top hgen
  rintro _ ⟨i, rfl⟩
  simp [GradedAlgHom.coe_toAlgHom, hC, he]

end TauCeti.BraidedTensorProduct
