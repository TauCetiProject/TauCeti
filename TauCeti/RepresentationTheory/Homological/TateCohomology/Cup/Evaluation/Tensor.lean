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
`Ĥᵖ(G, M ⊗ X) × Ĥ^q(G, Hom(X, A)) → Ĥ^{p+q}(G, M ⊗ A)`. It is natural in `M`, `X` and `A`, and for
`M = k` it is `TauCeti.TateCohomology.cupEv`.

## Main definitions

* `TauCeti.TateCohomology.cupEvTensor`: the pairing. The evaluation is
  `CategoryTheory.MonoidalClosed.tensorEv`.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Rep

namespace TauCeti.TateCohomology

section Pairing

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

/-- **The cup product followed by evaluation, with an additional tensor factor**,
`Ĥᵖ(G, M ⊗ X) × Ĥ^q(G, Homₖ(X, A)) → Ĥ^r(G, M ⊗ A)` for `p + q = r`. For `M = k` this is
`TauCeti.TateCohomology.cupEv`. -/
def cupEvTensor (M X A : Rep k G) (p q r : ℤ) (h : p + q = r) :
    tateCohomology (M ⊗ X) p →ₗ[k] tateCohomology ((ihom X).obj A) q →ₗ[k]
      tateCohomology (M ⊗ A) r :=
  (cup (M ⊗ X) ((ihom X).obj A) p q r h).compr₂
    ((tateCohomologyFunctor r).map (MonoidalClosed.tensorEv M X A)).hom

/-- The pairing `cupEvTensor` is the image of the cup product under the evaluation. -/
theorem cupEvTensor_apply (M X A : Rep k G) (p q r : ℤ) (h : p + q = r)
    (x : tateCohomology (M ⊗ X) p) (y : tateCohomology ((ihom X).obj A) q) :
    cupEvTensor M X A p q r h x y = (tateCohomologyFunctor r).map (MonoidalClosed.tensorEv M X A)
      (cup (M ⊗ X) ((ihom X).obj A) p q r h x y) :=
  (rfl)

/-- The pairing `cupEvTensor` is natural in the additional tensor factor. -/
theorem cupEvTensor_map_whiskerRight {M M' : Rep k G} (g : M ⟶ M') (X A : Rep k G) (p q r : ℤ)
    (h : p + q = r) (x : tateCohomology (M ⊗ X) p) (y : tateCohomology ((ihom X).obj A) q) :
    cupEvTensor M' X A p q r h ((tateCohomologyFunctor p).map (g ▷ X) x) y =
      (tateCohomologyFunctor r).map (g ▷ A) (cupEvTensor M X A p q r h x y) := by
  have e := congrArg (tateCohomologyFunctor r).map
    (MonoidalClosed.whiskerRight_comp_tensorEv g X A)
  rw [Functor.map_comp, Functor.map_comp] at e
  rw [cupEvTensor_apply, cupEvTensor_apply, cup_map_left]
  exact ConcreteCategory.congr_hom e _

/-- The pairing `cupEvTensor` is natural in the target `A` of the evaluation. -/
theorem cupEvTensor_map_right (M X : Rep k G) {A A' : Rep k G} (φ : A ⟶ A') (p q r : ℤ)
    (h : p + q = r) (x : tateCohomology (M ⊗ X) p) (y : tateCohomology ((ihom X).obj A) q) :
    cupEvTensor M X A' p q r h x ((tateCohomologyFunctor q).map ((ihom X).map φ) y) =
      (tateCohomologyFunctor r).map (M ◁ φ) (cupEvTensor M X A p q r h x y) := by
  have e := congrArg (tateCohomologyFunctor r).map
    (MonoidalClosed.whiskerLeft_ihom_map_comp_tensorEv M X φ)
  rw [Functor.map_comp, Functor.map_comp] at e
  rw [cupEvTensor_apply, cupEvTensor_apply, cup_map_right]
  exact ConcreteCategory.congr_hom e _

/-- The pairing `cupEvTensor` is natural in the source `X` of the evaluation: a morphism
`f : X ⟶ X'` and precomposition with `f` are adjoint. -/
theorem cupEvTensor_map_whiskerLeft (M : Rep k G) {X X' : Rep k G} (f : X ⟶ X') (A : Rep k G)
    (p q r : ℤ) (h : p + q = r) (x : tateCohomology (M ⊗ X) p)
    (y : tateCohomology ((ihom X').obj A) q) :
    cupEvTensor M X' A p q r h ((tateCohomologyFunctor p).map (M ◁ f) x) y =
      cupEvTensor M X A p q r h x
        ((tateCohomologyFunctor q).map ((MonoidalClosed.pre f).app A) y) := by
  have e := congrArg (tateCohomologyFunctor r).map
    (MonoidalClosed.whiskerLeft_pre_app_comp_tensorEv M f A)
  rw [Functor.map_comp, Functor.map_comp] at e
  rw [cupEvTensor_apply, cupEvTensor_apply, cup_map_right, cup_map_left]
  exact (ConcreteCategory.congr_hom e _).symm

/-- For `M = k` the pairing `cupEvTensor` is the pairing `cupEv`. -/
theorem map_leftUnitor_cupEvTensor (X A : Rep k G) (p q r : ℤ) (h : p + q = r)
    (x : tateCohomology (𝟙_ (Rep k G) ⊗ X) p) (y : tateCohomology ((ihom X).obj A) q) :
    (tateCohomologyFunctor r).map (λ_ A).hom (cupEvTensor (𝟙_ (Rep k G)) X A p q r h x y) =
      cupEv X A p q r h ((tateCohomologyFunctor p).map (λ_ X).hom x) y := by
  have e := congrArg (tateCohomologyFunctor r).map
    (MonoidalClosed.tensorEv_tensorUnit_comp_leftUnitor_hom X A)
  rw [Functor.map_comp, Functor.map_comp] at e
  rw [cupEvTensor_apply, cupEv_apply, cup_map_left]
  exact ConcreteCategory.congr_hom e _

end Pairing

end TauCeti.TateCohomology
