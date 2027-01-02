/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.DemazureProduct
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.AffineWeyl
import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.SimpleReflection

/-!
# Chains between two lattice chains whose relative position is a Demazure product

Let `B` be a subring of a commutative ring `K`, and let `ξ ∈ B` be a unit of `K`. The relative
position of two translates of the standard chain of lattices in `K^(n+1)` is an element of the
Iwahori–Weyl group `ℤ^(n+1) ⋊ S_(n+1)` (`TauCeti.ProjectiveLattice.HasChainPosition`). If two chains
are in relative position `u v`, there is a chain between them in the relative positions `u` and `v`
(`TauCeti.ProjectiveLattice.HasChainPosition.exists_of_mul`). This file proves the same for the
Demazure product `u ⋆ v` (`RootPairing.Base.iwahoriWeylDemazureMul`).

In terms of the stabilizer `I` of the standard chain and the lifts `m_w`, this says that
`I m_(u ⋆ v) I` is contained in `I m_u I m_v I`.

The proof is by induction on the length `ℓ(v)`. Let `s` be the transposition of two adjacent indices
with `ℓ(v s) > ℓ(v)`, and let `z = u ⋆ v`. Then `u ⋆ (v s)` is the longer one of `z` and `z s`. In
both cases there is a chain in the relative positions `z` and `s` between the two given chains
(`TauCeti.ProjectiveLattice.HasChainPosition.exists_swap_right_of_gt` for `z`, and
`TauCeti.ProjectiveLattice.HasChainPosition.exists_of_mul` for `z s`).

## Main results

* `TauCeti.ProjectiveLattice.HasChainPosition.exists_of_demazureMul`: between two chains in relative
  position `u ⋆ v` there is a chain in the relative positions `u` and `v`.

## References

* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, §2.5.
-/

public section

open Equiv SemidirectProduct TauCeti.GeneralLinear

namespace TauCeti.ProjectiveLattice

universe v

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
  {ξ : B} {hξ : IsUnit (algebraMap B K ξ)} {n : ℕ}
  [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]

/-- **A chain between two chains in relative position a Demazure product.** Let `z` be the Demazure
product `u ⋆ v`. If `Λ` and `Λ''` are in relative position `z`, there is a chain `Λ'` such that `Λ`
and `Λ'` are in relative position `u`, and `Λ'` and `Λ''` are in relative position `v`. -/
theorem HasChainPosition.exists_of_demazureMul
    {u v z : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
    {Λ Λ'' : Fin (n + 1) → ProjectiveLattice B K (Fin (n + 1) → K)}
    (h : HasChainPosition hξ z Λ Λ'')
    (hz : diagonalExtendedAffineWeylGroupMulEquiv (n + 1) z =
      (diagonalRootBase.{v} n).iwahoriWeylDemazureMul
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) u)
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v)) :
    ∃ Λ', HasChainPosition hξ u Λ Λ' ∧ HasChainPosition hξ v Λ' Λ'' := by
  induction v using iwahoriWeyl_induction_right.{v} (n := n) generalizing z Λ'' with
  | one =>
    obtain rfl : z = u * 1 := by simpa using hz
    exact h.exists_of_mul
  | mul_zero v τ hτ ih =>
    obtain ⟨y, hy⟩ := (diagonalExtendedAffineWeylGroupMulEquiv.{v} (n + 1)).surjective
      ((diagonalRootBase.{v} n).iwahoriWeylDemazureMul
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) u)
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v))
    rw [map_mul, RootPairing.Base.iwahoriWeylDemazureMul_mul_of_length_eq_zero _ _ _ hτ, ← hy,
      ← map_mul, EmbeddingLike.apply_eq_iff_eq] at hz
    obtain ⟨Λ₁, h₁, h₂⟩ := (hz ▸ h).exists_of_mul
    obtain ⟨Λ', h₃, h₄⟩ := ih h₁ hy
    refine ⟨Λ', h₃, h₄.mul_of_length_mul_eq h₂ ?_⟩
    rw [map_mul, RootPairing.Base.iwahoriWeylLength_mul_of_right_eq_zero _ _ hτ, hτ, add_zero]
  | mul_swap v j hv ih =>
    obtain ⟨y, hy⟩ := (diagonalExtendedAffineWeylGroupMulEquiv.{v} (n + 1)).surjective
      ((diagonalRootBase.{v} n).iwahoriWeylDemazureMul
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) u)
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) v))
    rw [← affineSimpleReflection_some] at hv hz ⊢
    -- There is a chain in the relative positions `y = u ⋆ v` and `s`.
    obtain ⟨Λ₁, h₁, h₂⟩ : ∃ Λ₁, HasChainPosition hξ y Λ Λ₁ ∧
        HasChainPosition hξ (affineSimpleReflection n (some j)) Λ₁ Λ'' := by
      obtain hyj | hyj :=
        iwahoriWeylLength_mul_affineSimpleReflection_eq_or.{v} j.pos.ne' (some j) y
      · obtain rfl := (diagonalExtendedAffineWeylGroupMulEquiv.{v} (n + 1)).injective <|
          hz.trans (iwahoriWeylDemazureMul_mul_affineSimpleReflection_of_lt hy (by omega)).symm
        exact h.exists_of_mul
      · obtain rfl := (diagonalExtendedAffineWeylGroupMulEquiv.{v} (n + 1)).injective <|
          hz.trans (iwahoriWeylDemazureMul_mul_affineSimpleReflection_of_gt hy hv (by omega)).symm
        rw [affineSimpleReflection_some] at hyj ⊢
        exact h.exists_swap_right_of_gt (by omega)
    obtain ⟨Λ', h₃, h₄⟩ := ih h₁ hy
    exact ⟨Λ', h₃,
      h₄.mul_of_length_mul_eq h₂ (iwahoriWeylLength_mul_affineSimpleReflection_of_lt hv)⟩

end TauCeti.ProjectiveLattice
