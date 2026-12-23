/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.RepresentationTheory.Rep.Free

/-!
# Tensor products with the regular representation

Let `G` be a group and `k` a commutative ring. For a representation `A` of `G` the map
`g ⊗ a ↦ g ⊗ g⁻¹ a` is an isomorphism of representations
`k[G] ⊗ A ≅ k[G] ⊗ A₀` (`Rep.leftRegularTensorIso`), where `A₀` is the underlying module of `A` with
the trivial action. The representation `k[G] ⊗ A₀` is free over `k[G]` when `A` is free over `k`.

Consequently, if the underlying module of `A` is projective over `k`, then `k[G] ⊗ A` is a
projective object of `Rep k G`, and so is `A ⊗ P` for every projective representation `P`, which is
a retract of a free representation `k[G] ⊗ k[α]₀`. Tensoring on the left with `A` therefore sends
projective representations to projective representations, and it is exact when the underlying
module of `A` is flat, since exactness in `Rep k G` is tested on underlying modules. These are the
inputs needed to tensor a projective resolution of the trivial representation with `A`.

## Main definitions

* `Representation.leftRegularTensorEquiv`, `Rep.leftRegularTensorIso`: the isomorphism
  `k[G] ⊗ A ≅ k[G] ⊗ A₀`.
* `Rep.diagonalSuccIsoLeftRegularTensor`: the isomorphism `k[G^{n+1}] ≅ k[G] ⊗ k[Gⁿ]` of
  representations with the diagonal actions.

## Main results

* `Rep.projective_leftRegular_tensor`: `k[G] ⊗ A` is projective if `A` is projective over `k`.
* `Rep.projective_tensor`: `A ⊗ P` is projective if `A` is projective over `k` and `P` is a
  projective representation.
* `Rep.preservesProjectiveObjects_tensorLeft`: tensoring on the left with a representation which is
  projective over `k` preserves projective objects.
* `Rep.preservesFiniteLimits_tensorLeft`: tensoring on the left with a representation which is flat
  over `k` preserves finite limits.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, Corollary 5.7.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct MonoidAlgebra

universe u

namespace Representation

variable {k G V : Type u} [CommRing k] [AddCommGroup V] [Module k V]

section Twist

/-- The `k`-linear map `k[G] ⊗ V → k[G] ⊗ V` sending `g ⊗ v` to `g ⊗ φ g v`. -/
private noncomputable def twistTensor (φ : G → V →ₗ[k] V) : k[G] ⊗[k] V →ₗ[k] k[G] ⊗[k] V :=
  TensorProduct.lift <| Finsupp.linearCombination k
      (fun g ↦ TensorProduct.mk k k[G] V (MonoidAlgebra.single g 1) ∘ₗ φ g) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

private theorem twistTensor_single_tmul (φ : G → V →ₗ[k] V) (g : G) (r : k) (v : V) :
    twistTensor φ (MonoidAlgebra.single g r ⊗ₜ v) = MonoidAlgebra.single g r ⊗ₜ φ g v := by
  simp [twistTensor, TensorProduct.smul_tmul']

private theorem twistTensor_comp_twistTensor {φ ψ : G → V →ₗ[k] V}
    (h : ∀ g v, φ g (ψ g v) = v) : twistTensor φ ∘ₗ twistTensor ψ = .id := by
  ext g v
  simp [twistTensor_single_tmul, h]

end Twist

variable [Group G] (ρ : Representation k G V)

/-- **Untwisting a tensor product with the regular representation.** The equivalence
`k[G] ⊗ V ≃ k[G] ⊗ V₀`, `g ⊗ v ↦ g ⊗ ρ(g⁻¹) v`, where `V₀` is `V` with the trivial action. -/
noncomputable def leftRegularTensorEquiv :
    ((leftRegular k G).tprod ρ).Equiv ((leftRegular k G).tprod (trivial k G V)) :=
  .mk (.ofLinearMap (twistTensor fun g ↦ ρ g⁻¹) (twistTensor fun g ↦ ρ g)
    (twistTensor_comp_twistTensor fun g ↦ ρ.inv_self_apply g)
    (twistTensor_comp_twistTensor fun g ↦ ρ.self_inv_apply g))
    fun g ↦ by
      ext h v
      simp [twistTensor_single_tmul, ofMulAction_single, mul_inv_rev]

@[simp]
theorem leftRegularTensorEquiv_apply_single_tmul (g : G) (r : k) (v : V) :
    leftRegularTensorEquiv ρ (MonoidAlgebra.single g r ⊗ₜ v) =
      MonoidAlgebra.single g r ⊗ₜ ρ g⁻¹ v :=
  twistTensor_single_tmul _ g r v

@[simp]
theorem leftRegularTensorEquiv_symm_apply_single_tmul (g : G) (r : k) (v : V) :
    (leftRegularTensorEquiv ρ).symm (MonoidAlgebra.single g r ⊗ₜ v) =
      MonoidAlgebra.single g r ⊗ₜ ρ g v :=
  twistTensor_single_tmul _ g r v

end Representation

namespace Rep

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)

/-- **Untwisting a tensor product with the regular representation.** The isomorphism
`k[G] ⊗ A ≅ k[G] ⊗ A₀`, `g ⊗ a ↦ g ⊗ g⁻¹ a`, where `A₀` is the underlying module of `A` with the
trivial action (`Representation.leftRegularTensorEquiv`). This is the linear form of
`Action.leftRegularTensorIso`. -/
noncomputable abbrev leftRegularTensorIso :
    leftRegular k G ⊗ A ≅ leftRegular k G ⊗ trivial k G A.V :=
  mkIso A.ρ.leftRegularTensorEquiv

variable (k G) in
/-- The isomorphism `k[G^{n+1}] ≅ k[G] ⊗ k[Gⁿ]` of representations, where `G` acts diagonally on
both sides, obtained from `Rep.diagonalSuccIsoTensorTrivial` by untwisting
(`Rep.leftRegularTensorIso`). This is the linear form of `Action.diagonalSucc`. -/
noncomputable abbrev diagonalSuccIsoLeftRegularTensor (n : ℕ) :
    diagonal k G (n + 1) ≅ leftRegular k G ⊗ diagonal k G n :=
  diagonalSuccIsoTensorTrivial k G n ≪≫ (leftRegularTensorIso (diagonal k G n)).symm

/-! ### Projectivity -/

/-- `k[G] ⊗ V₀` is projective for a projective `k`-module `V` with the trivial action: it is a
retract of the free representation `k[G] ⊗ k[V]₀`. -/
private theorem projective_leftRegular_tensor_trivial (V : Type u) [AddCommGroup V] [Module k V]
    [Module.Projective k V] : Projective (leftRegular k G ⊗ trivial k G V) := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective k V›
  let r : Retract (ModuleCat.of k V) (ModuleCat.of k k[V]) :=
    { i := ModuleCat.ofHom ((MonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ s)
      r := ModuleCat.ofHom
        (Finsupp.linearCombination k id ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
      retract := by
        ext v
        simpa using LinearMap.congr_fun hs v }
  have : Projective (leftRegular k G ⊗ trivial k G k[V]) :=
    Projective.of_iso (leftRegularTensorTrivialIsoFree k G V).symm inferInstance
  let r' : Retract (leftRegular k G ⊗ trivial k G V) (leftRegular k G ⊗ trivial k G k[V]) :=
    (r.map (trivialFunctor k G)).map (tensorLeft (leftRegular k G))
  exact r'.projective

/-- If the underlying module of `A` is projective over `k`, then `k[G] ⊗ A` is projective. -/
instance projective_leftRegular_tensor [Module.Projective k A.V] :
    Projective (leftRegular k G ⊗ A) :=
  Projective.of_iso (leftRegularTensorIso A).symm (projective_leftRegular_tensor_trivial A.V)

/-- If the underlying module of `A` is projective over `k`, then `A ⊗ P` is projective for every
projective representation `P`. -/
instance projective_tensor (P : Rep k G) [Module.Projective k A.V] [Projective P] :
    Projective (A ⊗ P) := by
  classical
  -- `A ⊗ k[G] ⊗ k[α]₀ ≅ k[G] ⊗ (A ⊗ k[α]₀)`, and `A ⊗ k[α]₀` is projective over `k`.
  have : Module.Projective k (A ⊗ trivial k G k[P.V]).V :=
    inferInstanceAs (Module.Projective k (A.V ⊗[k] k[P.V]))
  have : Projective (A ⊗ free k G P.V) :=
    Projective.of_iso ((α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso A (leftRegularTensorTrivialIsoFree k G P.V))
      (projective_leftRegular_tensor (A ⊗ trivial k G k[P.V]))
  let r : Retract (A ⊗ P) (A ⊗ free k G P.V) := (retractFree P).map (tensorLeft A)
  exact r.projective

/-- Tensoring on the left with a representation which is projective over `k` preserves projective
objects. -/
instance preservesProjectiveObjects_tensorLeft [Module.Projective k A.V] :
    (tensorLeft A).PreservesProjectiveObjects where
  projective_obj _ := projective_tensor A _

/-! ### Exactness -/

/-- Tensoring on the left with `A` and then forgetting the action is forgetting the action and then
tensoring with the underlying module of `A`. -/
private noncomputable def tensorLeftCompForget₂Iso :
    forget₂ (Rep k G) (ModuleCat k) ⋙ tensorLeft (ModuleCat.of k A.V) ≅
      tensorLeft A ⋙ forget₂ (Rep k G) (ModuleCat k) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- Tensoring on the left with a representation which is flat over `k` preserves finite limits.
Finite colimits are preserved by every `tensorLeft A`, a left adjoint. -/
instance preservesFiniteLimits_tensorLeft [Module.Flat k A.V] :
    PreservesFiniteLimits (tensorLeft A) :=
  have := preservesFiniteLimits_of_natIso (tensorLeftCompForget₂Iso A)
  preservesFiniteLimits_of_reflects_of_preserves _ (forget₂ (Rep k G) (ModuleCat k))

end Rep
