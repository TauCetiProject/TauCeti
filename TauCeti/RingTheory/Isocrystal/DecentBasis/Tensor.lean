/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Submodule
public import TauCeti.RingTheory.Isocrystal.DecentBasis.Fiber
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tensor products of decent fibres

For two semilinear maps with decent bases of the same period, the tensor product of the bases
is decent of that period. On a pure tensor of basis vectors the two Newton exponents add.
The comparison `LinearMap.decentFiberTensorEquiv` identifies the tensor product of the two
decent fibres over the coefficient ring with the decent fibre of the tensor product map.
Its underlying map sends a pure tensor to the same tensor in the ambient space, so the
comparison is independent of the decent bases used to prove it is an isomorphism.

This is the binary tensor comparison for Chen's decent fibre functor
(*Composantes connexes géométriques de la tour des espaces de modules de groupes p-divisibles*,
Ann. Sci. Éc. Norm. Supér. 47 (2014), §3.1).
-/

public section

open scoped TensorProduct
open Module

namespace LinearMap

variable {L V W ι κ : Type*} [Field L] [AddCommGroup V] [Module L V]
  [AddCommGroup W] [Module L W]
  {σ : L →+* L} {Φ : V →ₛₗ[σ] V} {Ψ : W →ₛₗ[σ] W} {π : L} {r : ℕ}
  {e : Basis ι L V} {f : Basis κ L W} {a : ι → ℤ} {b : κ → ℤ}

private theorem iterate_tensorProduct_basis (hπ : π ≠ 0)
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) (hf : ∀ j, Ψ^[r] (f j) = π ^ b j • f j)
    (ij : ι × κ) :
    (TensorProduct.map Φ Ψ)^[r] ((e.tensorProduct f) ij) =
      π ^ (a ij.1 + b ij.2) • (e.tensorProduct f) ij := by
  have iterate_tmul (x : V) (y : W) (n : ℕ) :
      (TensorProduct.map Φ Ψ)^[n] (x ⊗ₜ[L] y) = Φ^[n] x ⊗ₜ[L] Ψ^[n] y := by
    induction n with
    | zero => simp
    | succ n ih => simp only [Function.iterate_succ_apply', ih, TensorProduct.map_tmul]
  simp only [Basis.tensorProduct_apply', iterate_tmul, he, hf,
    TensorProduct.smul_tmul_smul, zpow_add₀ hπ]

variable {K Γ₀ : Type*} [CommRing K] [Algebra K L] [FaithfulSMul K L]
  [Module K V] [IsScalarTower K L V] [Module K W] [IsScalarTower K L W]
  [Finite ι] [Finite κ] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

variable (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
  (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
  (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) (hf : ∀ j, Ψ^[r] (f j) = π ^ b j • f j)

/-- The tensor product over `K` of two decent fibres is canonically isomorphic to the decent
fibre of the tensor product map over `L`, given decent bases of a common period and the
valuation and fixed-scalar hypotheses of `LinearMap.decentFiberBasis`. -/
noncomputable def decentFiberTensorEquiv :
    Φ.decentFiber K π r ⊗[K] Ψ.decentFiber K π r ≃ₗ[K]
      (TensorProduct.map Φ Ψ).decentFiber K π r :=
  ((decentFiberBasis hv hπ hvπ hK he).tensorProduct (decentFiberBasis hv hπ hvπ hK hf)).equiv
    (decentFiberBasis hv hπ hvπ hK (iterate_tensorProduct_basis hπ he hf)) (Equiv.refl _)

/-- The tensor comparison of decent fibres realizes the canonical tensor map into the ambient
tensor product. -/
theorem subtype_comp_decentFiberTensorEquiv :
    (decentFiber K (TensorProduct.map Φ Ψ) π r).subtype.comp
        (decentFiberTensorEquiv hv hπ hvπ hK he hf).toLinearMap =
      (Φ.decentFiber K π r).tensorProductMap (Ψ.decentFiber K π r) := by
  apply ((decentFiberBasis hv hπ hvπ hK he).tensorProduct
    (decentFiberBasis hv hπ hvπ hK hf)).ext
  intro ij
  simp only [decentFiberTensorEquiv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Basis.equiv_apply, Equiv.refl_apply, Submodule.subtype_apply]
  simp only [coe_decentFiberBasis, Basis.tensorProduct_apply', Submodule.tensorProductMap_tmul]

/-- On pure tensors, the decent-fibre tensor comparison sends the factors to their ambient pure
tensor. -/
@[simp]
theorem coe_decentFiberTensorEquiv_tmul (x : Φ.decentFiber K π r) (y : Ψ.decentFiber K π r) :
    (↑(decentFiberTensorEquiv hv hπ hvπ hK he hf (x ⊗ₜ[K] y)) : V ⊗[L] W) =
      (x : V) ⊗ₜ[L] (y : W) := by
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
    Submodule.tensorProductMap_tmul] using
    DFunLike.congr_fun (subtype_comp_decentFiberTensorEquiv hv hπ hvπ hK he hf) (x ⊗ₜ[K] y)

end LinearMap
