/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.InvariantForm.Unitarizable
public import TauCeti.RepresentationTheory.Tensor.Pi.External
public import TauCeti.LinearAlgebra.PiTensorProduct.SesquilinearForm

/-!
# Unitarizability of external tensor products

Let `ρ i` be representations of monoids `G i` over `ℝ` or `ℂ`, for `i` in a finite set. The product
of invariant sesquilinear forms on the `ρ i` is invariant under `∏ i, G i`. So the external tensor
product of unitarizable representations is unitarizable. Conversely, if an external tensor product
of nonzero representations is unitarizable, then so is each factor `ρ j`: it embeds in the external
tensor product, as the pure tensors with fixed nonzero entries in the slots `i ≠ j`. If one factor
is zero, then so is the tensor product, and nothing can be said about the others.

## Main results

* `Representation.IsInvariantSesqForm.piExternalTensor`: products of invariant forms are invariant.
* `Representation.isUnitarizable_piExternalTensor_iff`: an external tensor product of a finite
  family of nonzero representations is unitarizable exactly when each factor is.
* `Representation.Equiv.isUnitarizable_iff_forall`: the same for a representation which is
  equivalent to such an external tensor product.
-/

public section

open scoped TensorProduct

namespace Representation

variable {ι : Type*} [Finite ι] {G V : ι → Type*} [∀ i, Monoid (G i)]

/-- The product of invariant sesquilinear forms is invariant for the external tensor product. -/
theorem IsInvariantSesqForm.piExternalTensor {R : Type*} [CommSemiring R] [StarRing R]
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)] {ρ : ∀ i, Representation R (G i) (V i)}
    {B : ∀ i, V i →ₗ⋆[R] V i →ₗ[R] R} (hB : ∀ i, IsInvariantSesqForm (ρ i) (B i)) :
    IsInvariantSesqForm (Representation.piExternalTensor ρ) (PiTensorProduct.sesqForm B) :=
  isInvariantSesqForm_iff.2 fun g x y ↦ by
    rw [piExternalTensor_apply, PiTensorProduct.sesqForm_map_map]
    congr! with i
    ext x y
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, (hB i).apply]

variable {𝕜 : Type*} [RCLike 𝕜] [∀ i, AddCommGroup (V i)] [∀ i, Module 𝕜 (V i)]
  {ρ : ∀ i, Representation 𝕜 (G i) (V i)}

/-- The external tensor product of a finite family of unitarizable representations is
unitarizable. -/
theorem IsUnitarizable.piExternalTensor (h : ∀ i, (ρ i).IsUnitarizable) :
    (Representation.piExternalTensor ρ).IsUnitarizable := by
  choose B hB hinv using fun i ↦ isUnitarizable_iff.1 (h i)
  exact isUnitarizable_iff.2 ⟨_, inferInstance, .piExternalTensor hinv⟩

/-- **Unitarizability of external tensor products.** The external tensor product of a finite family
of nonzero representations is unitarizable exactly when each factor is. -/
@[simp]
theorem isUnitarizable_piExternalTensor_iff [∀ i, Nontrivial (V i)] :
    (piExternalTensor ρ).IsUnitarizable ↔ ∀ i, (ρ i).IsUnitarizable := by
  classical
  refine ⟨fun h j ↦ ?_, .piExternalTensor⟩
  choose v hv using fun i ↦ exists_ne (0 : V i)
  exact (h.comp (MonoidHom.mulSingle G j)).of_injective (piExternalTensorSlot ρ v j)
    (piExternalTensorSlot_injective ρ fun i _ ↦ hv i)

/-- **Unitarizability is tested on the tensor factors**: a representation which is equivalent to the
external tensor product of a finite family of nonzero representations is unitarizable exactly when
each of them is. -/
theorem Equiv.isUnitarizable_iff_forall [∀ i, Nontrivial (V i)] {W : Type*} [AddCommMonoid W]
    [Module 𝕜 W] {τ : Representation 𝕜 (∀ i, G i) W}
    (e : τ.Equiv (Representation.piExternalTensor ρ)) :
    τ.IsUnitarizable ↔ ∀ i, (ρ i).IsUnitarizable :=
  e.isUnitarizable_iff.trans isUnitarizable_piExternalTensor_iff

end Representation
