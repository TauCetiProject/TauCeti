/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.LinearAlgebra.LeftExact

/-!
# Linear maps out of a finitely presented module into a flat tensor product

Let `M` be a finitely presented module over a commutative ring `R` and `P` a flat `R`-module.
For every `R`-module `Q`, the canonical map `P ⊗[R] (M →ₗ[R] Q) → (M →ₗ[R] P ⊗[R] Q)`, sending
`p ⊗ f` to `m ↦ p ⊗ f m` (Mathlib's `TensorProduct.lTensorHomToHomLTensor`), is bijective
(`TensorProduct.lTensorHomToHomLTensor_bijective`). Mathlib has the case of a finite projective
`M` and an arbitrary `P` (`TensorProduct.lTensorHomEquivHomLTensor`), and the analogous statement
for scalar extension along a flat algebra (`Module.FinitePresentation.isBaseChange_map`).
Specializing to `Q = R` yields bijectivity of `dualTensorHom R M N` for finitely presented `M`
and flat `N` (`TauCeti.dualTensorHom_bijective_of_finitePresentation_of_flat`).

A finite presentation `R^k → R^m → M → 0` gives left exact sequences
`0 → Hom(M, Q) → Hom(R^m, Q) → Hom(R^k, Q)`, which stay left exact after tensoring with the flat
`P`. The five lemma compares them with the corresponding sequence for `P ⊗[R] Q`, using the finite
free case.

This is the degree-zero case of the comparison `P ⊗ Extⁿ(M, Q) ≅ Extⁿ(M, P ⊗ Q)` for a finite
module `M` over a Noetherian ring (`ModuleCat.tensorExt_bijective`).

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8, Cambridge
  University Press (1986), Theorem 7.11.
-/

public section

namespace TensorProduct

variable {R : Type*} [CommRing R] (M P Q : Type*) [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

/-- **Linear maps out of a finitely presented module commute with flat tensor products.** For `M`
finitely presented and `P` flat, the map `P ⊗[R] (M →ₗ[R] Q) → (M →ₗ[R] P ⊗[R] Q)` sending
`p ⊗ f` to `m ↦ p ⊗ f m` is bijective. -/
theorem lTensorHomToHomLTensor_bijective [Module.FinitePresentation R M] [Module.Flat R P] :
    Function.Bijective (lTensorHomToHomLTensor (RingHom.id R) M P Q) := by
  obtain ⟨n, m, π, g, hπ, hgπ⟩ := Module.FinitePresentation.exists_fin' R M
  have hfree (k : ℕ) :
      Function.Bijective (lTensorHomToHomLTensor (RingHom.id R) (Fin k → R) P Q) := by
    have := (lTensorHomEquivHomLTensor R (Fin k → R) P Q).bijective
    rwa [← LinearEquiv.coe_toLinearMap, lTensorHomEquivHomLTensor_toLinearMap] at this
  -- Composition with a linear map on the source commutes with the comparison maps.
  have hcπ : LinearMap.lcomp R (P ⊗[R] Q) π ∘ₗ lTensorHomToHomLTensor (RingHom.id R) M P Q =
      lTensorHomToHomLTensor (RingHom.id R) (Fin n → R) P Q ∘ₗ (LinearMap.lcomp R Q π).lTensor P :=
    TensorProduct.ext' fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
  have hcg :
      LinearMap.lcomp R (P ⊗[R] Q) g ∘ₗ lTensorHomToHomLTensor (RingHom.id R) (Fin n → R) P Q =
        lTensorHomToHomLTensor (RingHom.id R) (Fin m → R) P Q ∘ₗ
          (LinearMap.lcomp R Q g).lTensor P :=
    TensorProduct.ext' fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
  have hπQ := LinearMap.lcomp_injective_of_surjective (S := R) (N := Q) π hπ
  have hπPQ := LinearMap.lcomp_injective_of_surjective (S := R) (N := P ⊗[R] Q) π hπ
  exact LinearMap.bijective_of_bijective_of_injective_of_left_exact
    (f₁ := (LinearMap.lcomp R Q π).lTensor P) (f₂ := (LinearMap.lcomp R Q g).lTensor P)
    (g₁ := LinearMap.lcomp R (P ⊗[R] Q) π) (g₂ := LinearMap.lcomp R (P ⊗[R] Q) g)
    (i₁ := lTensorHomToHomLTensor (RingHom.id R) M P Q)
    (i₂ := lTensorHomToHomLTensor (RingHom.id R) (Fin n → R) P Q)
    (i₃ := lTensorHomToHomLTensor (RingHom.id R) (Fin m → R) P Q) hcπ hcg
    (Module.Flat.lTensor_exact P (LinearMap.exact_lcomp_of_exact_of_surjective Q hgπ hπ))
    (LinearMap.exact_lcomp_of_exact_of_surjective _ hgπ hπ) (hfree n) (hfree m).1
    (Module.Flat.lTensor_preserves_injective_linearMap _ hπQ) hπPQ

end TensorProduct

open scoped TensorProduct in
/-- For a finitely presented module `M` and a flat module `N`, the canonical map
`Module.Dual R M ⊗[R] N → (M →ₗ[R] N)` (`dualTensorHom R M N`) is bijective. -/
theorem TauCeti.dualTensorHom_bijective_of_finitePresentation_of_flat {R : Type*} [CommRing R]
    (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.FinitePresentation R M] [Module.Flat R N] :
    Function.Bijective (dualTensorHom R M N) := by
  let e : (M →ₗ[R] N ⊗[R] R) ≃ₗ[R] (M →ₗ[R] N) :=
    LinearEquiv.arrowCongr (LinearEquiv.refl R M) (TensorProduct.rid R N)
  have hcomp : dualTensorHom R M N =
      (e.toLinearMap.comp (TensorProduct.lTensorHomToHomLTensor (RingHom.id R) M N R)).comp
        (TensorProduct.comm R (Module.Dual R M) N).toLinearMap := by
    ext f n m
    simp [e, dualTensorHom_apply]
  rw [hcomp]
  exact (e.bijective.comp (TensorProduct.lTensorHomToHomLTensor_bijective M N R)).comp
    (TensorProduct.comm R (Module.Dual R M) N).bijective
