/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Evaluation

/-!
# The evaluation cup product with an additional tensor factor

For representations `M`, `X`, `A` of a finite group `G`, the cup product followed by the evaluation
`(M ⊗ X) ⊗ Hom(X, A) ⟶ M ⊗ A` is a pairing
`Ĥᵖ(G, M ⊗ X) × Ĥ^q(G, Hom(X, A)) → Ĥ^{p+q}(G, M ⊗ A)`. It is natural in `M`, and for `M = k` it is
`TauCeti.TateCohomology.cupEv`.

## Main definitions

* `TauCeti.TateCohomology.tensorEv`: the evaluation with an additional tensor factor.
* `TauCeti.TateCohomology.cupEvTensor`, `TauCeti.TateCohomology.cupEvTensorRight`: the pairing.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Rep
open scoped TensorProduct

namespace TauCeti.TateCohomology

section Pairing

variable {k G : Type u} [CommRing k] [Group G]

/-- The evaluation with an additional tensor factor on the left,
`(M ⊗ X) ⊗ Homₖ(X, A) ⟶ M ⊗ A`, `(m ⊗ x) ⊗ ℓ ↦ m ⊗ ℓ x`. -/
def tensorEv (M X A : Rep k G) : (M ⊗ X) ⊗ (ihom X).obj A ⟶ M ⊗ A :=
  (α_ M X ((ihom X).obj A)).hom ≫ M ◁ (ihom.ev X).app A

/-- The evaluation with an additional tensor factor sends `(m ⊗ x) ⊗ ℓ` to `m ⊗ ℓ x`. -/
theorem tensorEv_hom_tmul (M X A : Rep k G) (m : M) (x : X) (ℓ : (ihom X).obj A) :
    (tensorEv M X A).hom ((m ⊗ₜ[k] x) ⊗ₜ[k] ℓ) =
      m ⊗ₜ[k] DFunLike.coe (F := X.V →ₗ[k] A.V) ℓ x :=
  congrArg (m ⊗ₜ[k] ·) (LinearMap.congr_fun (Rep.ihom_ev_app_hom X A) (x ⊗ₜ[k] ℓ))

/-- The evaluation with an additional tensor factor is natural in this factor. -/
theorem whiskerRight_comp_tensorEv {M M' : Rep k G} (g : M ⟶ M') (X A : Rep k G) :
    (g ▷ X) ▷ (ihom X).obj A ≫ tensorEv M' X A = tensorEv M X A ≫ g ▷ A := by
  simp only [tensorEv, Category.assoc, associator_naturality_left_assoc, whisker_exchange]

variable [Fintype G]

/-- **The cup product followed by evaluation, with an additional tensor factor**,
`Ĥᵖ(G, M ⊗ X) × Ĥ^q(G, Homₖ(X, A)) → Ĥ^r(G, M ⊗ A)` for `p + q = r`. For `M = k` this is
`TauCeti.TateCohomology.cupEv`. -/
def cupEvTensor (M X A : Rep k G) (p q r : ℤ) (h : p + q = r) :
    tateCohomology (M ⊗ X) p →ₗ[k] tateCohomology ((ihom X).obj A) q →ₗ[k]
      tateCohomology (M ⊗ A) r :=
  (cup (M ⊗ X) ((ihom X).obj A) p q r h).compr₂
    ((tateCohomologyFunctor r).map (tensorEv M X A)).hom

/-- The pairing `cupEvTensor` is the image of the cup product under the evaluation. -/
theorem cupEvTensor_apply (M X A : Rep k G) (p q r : ℤ) (h : p + q = r)
    (x : tateCohomology (M ⊗ X) p) (y : tateCohomology ((ihom X).obj A) q) :
    cupEvTensor M X A p q r h x y = (tateCohomologyFunctor r).map (tensorEv M X A)
      (cup (M ⊗ X) ((ihom X).obj A) p q r h x y) :=
  (rfl)

/-- The pairing `cupEvTensor` with a fixed second argument, as a linear map in the first one. -/
def cupEvTensorRight (M X A : Rep k G) (p q r : ℤ) (h : p + q = r)
    (y : tateCohomology ((ihom X).obj A) q) :
    tateCohomology (M ⊗ X) p →ₗ[k] tateCohomology (M ⊗ A) r :=
  (cupEvTensor M X A p q r h).flip y

/-- The map `cupEvTensorRight` is given by the pairing. -/
@[simp]
theorem cupEvTensorRight_apply (M X A : Rep k G) (p q r : ℤ) (h : p + q = r)
    (y : tateCohomology ((ihom X).obj A) q) (x : tateCohomology (M ⊗ X) p) :
    cupEvTensorRight M X A p q r h y x = cupEvTensor M X A p q r h x y :=
  (rfl)

/-- The pairing `cupEvTensor` is natural in the additional tensor factor. -/
theorem cupEvTensor_map_whiskerRight {M M' : Rep k G} (g : M ⟶ M') (X A : Rep k G) (p q r : ℤ)
    (h : p + q = r) (x : tateCohomology (M ⊗ X) p) (y : tateCohomology ((ihom X).obj A) q) :
    cupEvTensor M' X A p q r h ((tateCohomologyFunctor p).map (g ▷ X) x) y =
      (tateCohomologyFunctor r).map (g ▷ A) (cupEvTensor M X A p q r h x y) := by
  have e := congrArg (tateCohomologyFunctor r).map (whiskerRight_comp_tensorEv g X A)
  rw [Functor.map_comp, Functor.map_comp] at e
  rw [cupEvTensor_apply, cupEvTensor_apply, cup_map_left]
  exact ConcreteCategory.congr_hom e _

/-- For `M = k` the pairing `cupEvTensor` is the pairing `cupEv`. -/
theorem map_leftUnitor_cupEvTensor (X A : Rep k G) (p q r : ℤ) (h : p + q = r)
    (x : tateCohomology (𝟙_ (Rep k G) ⊗ X) p) (y : tateCohomology ((ihom X).obj A) q) :
    (tateCohomologyFunctor r).map (λ_ A).hom (cupEvTensor (𝟙_ (Rep k G)) X A p q r h x y) =
      cupEv X A p q r h ((tateCohomologyFunctor p).map (λ_ X).hom x) y := by
  have e : tensorEv (𝟙_ (Rep k G)) X A ≫ (λ_ A).hom =
      (λ_ X).hom ▷ (ihom X).obj A ≫ (ihom.ev X).app A := by
    rw [tensorEv, Category.assoc]
    refine (congrArg (_ ≫ ·) (leftUnitor_naturality ((ihom.ev X).app A))).trans ?_
    rw [← Category.assoc]
    exact congrArg (· ≫ _) ((Iso.eq_inv_comp _).1 (leftUnitor_tensor_hom X _))
  have e' := congrArg (tateCohomologyFunctor r).map e
  rw [Functor.map_comp, Functor.map_comp] at e'
  rw [cupEvTensor_apply, cupEv_apply, cup_map_left]
  exact ConcreteCategory.congr_hom e' _

end Pairing

end TauCeti.TateCohomology
