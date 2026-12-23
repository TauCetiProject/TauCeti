/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.RingTheory.Flat.CategoryTheory
public import TauCeti.RepresentationTheory.Regular
import TauCeti.RepresentationTheory.Rep.Ihom

/-!
# Tensor products with the regular representation

Let `G` be a group and `k` a commutative ring. For a representation `A` of `G` the map
`g ⊗ a ↦ g ⊗ g⁻¹ a` is an isomorphism of representations
`k[G] ⊗ A ≅ k[G] ⊗ A₀` (`Rep.leftRegularTensorIso`), where `A₀` is the underlying module of `A` with
the trivial action. Linearizing the corresponding isomorphism of `G`-sets gives the isomorphism
`k[G^{n+1}] ≅ k[G] ⊗ k[Gⁿ]` of representations with the diagonal actions
(`Rep.diagonalSuccIsoLeftRegularTensor`).

If the underlying module of `A` is projective over `k`, then `A ⊗ P` is projective for every
projective representation `P` (`Rep.projective_tensorObj`), so tensoring on the left with `A` sends
projective representations to projective representations. It is exact when the underlying module
of `A` is flat, since exactness in `Rep k G` is tested on underlying modules. These are the inputs
needed to tensor a projective resolution of the trivial representation with `A`.

## Main definitions

* `Rep.leftRegularTensorIso`: the isomorphism `k[G] ⊗ A ≅ k[G] ⊗ A₀`.
* `Rep.diagonalSuccIsoLeftRegularTensor`: the isomorphism `k[G^{n+1}] ≅ k[G] ⊗ k[Gⁿ]` of
  representations with the diagonal actions.

## Main results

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

namespace Rep

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)

/-- **Untwisting a tensor product with the regular representation.** The isomorphism
`k[G] ⊗ A ≅ k[G] ⊗ A₀`, `g ⊗ a ↦ g ⊗ g⁻¹ a`, where `A₀` is the underlying module of `A` with the
trivial action (`Representation.leftRegularTensorEquivTrivial`). This is the linear form of
`Action.leftRegularTensorIso`. -/
noncomputable abbrev leftRegularTensorIso :
    leftRegular k G ⊗ A ≅ leftRegular k G ⊗ trivial k G A.V :=
  mkIso A.ρ.leftRegularTensorEquivTrivial

variable (k G) in
/-- The isomorphism `k[G^{n+1}] ≅ k[G] ⊗ k[Gⁿ]` of representations, where `G` acts diagonally on
both sides, sending `(g₀, g₁, ..., gₙ)` to `g₀ ⊗ (g₁, ..., gₙ)`. It is the linearization of
`Action.diagonalSuccIsoTensorDiagonal`. -/
noncomputable abbrev diagonalSuccIsoLeftRegularTensor (n : ℕ) :
    diagonal k G (n + 1) ≅ leftRegular k G ⊗ diagonal k G n :=
  linearizationOfMulActionIso k G (Fin (n + 1) → G) ≪≫
    (linearization k G).mapIso (Action.diagonalSuccIsoTensorDiagonal G n) ≪≫
    (Functor.Monoidal.μIso (linearization k G) _ _).symm ≪≫
    tensorIso (linearizationOfMulActionIso k G G) (linearizationOfMulActionIso k G (Fin n → G))

/-! ### Projectivity -/

/-- Tensoring on the left with a representation which is projective over `k` preserves projective
objects (`Rep.projective_tensorObj`). -/
instance preservesProjectiveObjects_tensorLeft [Module.Projective k A.V] :
    (tensorLeft A).PreservesProjectiveObjects where
  projective_obj _ := projective_tensorObj A _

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
