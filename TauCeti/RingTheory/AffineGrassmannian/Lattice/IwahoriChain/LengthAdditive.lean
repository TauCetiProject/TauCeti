/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.AffineWeyl
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.DoubleCoset.LengthAdditive
import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.SimpleReflection

/-!
# Factorization of relative positions of lattice chains when lengths add up

Let `B` be a subring of a commutative ring `K`, and let `ξ ∈ B` be a unit of `K`. The relative
position of two translates of the standard chain of lattices in `K^(n+1)` is an element of the
Iwahori–Weyl group `ℤ^(n+1) ⋊ S_(n+1)` (`TauCeti.ProjectiveLattice.HasChainPosition`). Let `ℓ` be
the Iwahori–Matsumoto length, and let `x` and `y` satisfy `ℓ(x y) = ℓ(x) + ℓ(y)`. If `Λ` and `Λ'`
are in relative position `x`, and `Λ'` and `Λ''` in relative position `y`, then `Λ` and `Λ''` are in
relative position `x y` (`TauCeti.ProjectiveLattice.HasChainPosition.mul_of_length_mul_eq`). This
file shows the converse: if `Λ` and `Λ''` are in relative position `x y`, then there is exactly one
such chain `Λ'` between them.

In terms of the stabilizer `I` of the standard chain and the lifts `m_w`, both statements together
say that the multiplication map from the twisted product of `I m_x I` and `I m_y I`, modulo `I` on
the right, to `I m_(x y) I / I` is bijective. The proof is by induction on `ℓ(y)`. If `y` has length
zero, then the lift of `y` normalizes `I`, so at most one chain is in relative position `y` to a
given one.

## Main results

* `TauCeti.ProjectiveLattice.HasChainPosition.eq_of_length_eq_zero`: at most one chain is in a given
  relative position of length zero to a given chain.
* `TauCeti.ProjectiveLattice.HasChainPosition.mul_iff_of_length_eq_zero`: cancellation of a relative
  position of length zero.
* `TauCeti.ProjectiveLattice.HasChainPosition.existsUnique_of_length_mul_eq`: unique factorization
  of a relative position `x y` if the lengths add up.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  `p`-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), 5–48, §2.
-/

public section

open Equiv _root_.Matrix TauCeti.GeneralLinear

namespace TauCeti.ProjectiveLattice

universe v

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
  {ξ : B} {hξ : IsUnit (algebraMap B K ξ)} {n : ℕ}
  [DecidableEq (diagonalRootDatum.{v} (n + 1)).rationalRootSystem.Component]
  {x y : PermutationWreathProduct (Multiplicative ℤ) (Perm (Fin (n + 1))) (Fin (n + 1))}
  {Λ Λ' Λ'' : Fin (n + 1) → ProjectiveLattice B K (Fin (n + 1) → K)}

/-- **At most one chain is in a given relative position of length zero to `Λ`.** -/
theorem HasChainPosition.eq_of_length_eq_zero
    (h : HasChainPosition hξ x Λ Λ') (h' : HasChainPosition hξ x Λ Λ'')
    (hx : (diagonalRootBase.{v} n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x) = 0) : Λ' = Λ'' := by
  obtain ⟨g, hg, hg'⟩ := hasChainPosition_iff.1 h
  obtain ⟨g₁, hg₁, hg₁'⟩ := hasChainPosition_iff.1 h'
  -- The matrices `g` and `g₁` differ by a matrix that is upper triangular modulo `ξ`.
  have hz := iwahoriWeylLift_inv_mul_mul_mem_map_upperTriangularCongruenceSubgroup_of_length_eq_zero
    rfl hξ.unit_spec hx <| forall_smul_standardChain_eq_iff.1 fun i ↦ (hg i).trans (hg₁ i).symm
  rw [mul_assoc, mul_assoc, ← mul_assoc, ← _root_.mul_inv_rev] at hz
  ext1 i
  simpa only [mul_smul, hg', hg₁'] using
    (forall_smul_standardChain_eq_iff (hξ := hξ)).2 hz i

/-- The uniqueness in `TauCeti.ProjectiveLattice.HasChainPosition.existsUnique_of_length_mul_eq` for
`y = τ s`, where `τ` has length zero and `s` is the transposition of two adjacent indices. -/
private theorem HasChainPosition.eq_of_length_mul_eq_add_one {k : Fin n}
    {Λ₁ Λ₂ : Fin (n + 1) → ProjectiveLattice B K (Fin (n + 1) → K)}
    (h₁ : HasChainPosition hξ x Λ Λ₁)
    (h₁' : HasChainPosition hξ (y * affineSimpleReflection n (some k)) Λ₁ Λ')
    (h₂ : HasChainPosition hξ x Λ Λ₂)
    (h₂' : HasChainPosition hξ (y * affineSimpleReflection n (some k)) Λ₂ Λ')
    (hy : (diagonalRootBase.{v} n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y) = 0)
    (hxy : (diagonalRootBase.{v} n).iwahoriWeylLength (diagonalExtendedAffineWeylGroupMulEquiv
        (n + 1) (x * (y * affineSimpleReflection n (some k)))) =
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x) + 1) : Λ₁ = Λ₂ := by
  have hx : (diagonalRootBase.{v} n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (x * y)) =
        (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x) := by
    rw [map_mul, RootPairing.Base.iwahoriWeylLength_mul_of_right_eq_zero _ _ hy]
  rw [← mul_assoc] at hxy
  rw [affineSimpleReflection_some] at h₁' h₂' hxy
  obtain ⟨M₁, hM₁, hM₁'⟩ := h₁'.exists_of_mul
  obtain ⟨M₂, hM₂, hM₂'⟩ := h₂'.exists_of_mul
  have h₁ := h₁.mul_of_length_mul_eq hM₁ (by omega)
  have h₂ := h₂.mul_of_length_mul_eq hM₂ (by omega)
  have hss : x * y * .inr (swap k.castSucc k.succ) * .inr (swap k.castSucc k.succ) = x * y := by
    rw [mul_assoc, ← map_mul, Equiv.swap_mul_self, map_one, mul_one]
  -- `M₁` and `M₂` are both the chain closest to `Λ` in the panel of `Λ'`.
  obtain rfl : M₁ = M₂ :=
    ((h₁.mul_swap_of_lt hM₁' (by omega)).existsUnique_mul_swap (k := k)
      (by rw [hss]; omega)).unique ⟨hasChainPosition_swap_comm.1 hM₁', by rwa [hss]⟩
      ⟨hasChainPosition_swap_comm.1 hM₂', by rwa [hss]⟩
  exact (hasChainPosition_inv_iff.2 hM₁).eq_of_length_eq_zero
    (hasChainPosition_inv_iff.2 hM₂) (by rw [map_inv, RootPairing.Base.iwahoriWeylLength_inv, hy])

/-- **Unique factorization of relative positions if the lengths add up.** If `Λ` and `Λ''` are in
relative position `x y`, and `ℓ(x y) = ℓ(x) + ℓ(y)`, then for exactly one chain `Λ'` the relative
position of `Λ` and `Λ'` is `x` and the one of `Λ'` and `Λ''` is `y`. -/
theorem HasChainPosition.existsUnique_of_length_mul_eq (h : HasChainPosition hξ (x * y) Λ Λ'')
    (hxy : (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (x * y)) =
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x) +
      (diagonalRootBase.{v} n).iwahoriWeylLength
        (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y)) :
    ∃! Λ', HasChainPosition hξ x Λ Λ' ∧ HasChainPosition hξ y Λ' Λ'' := by
  obtain ⟨Λ₁, h₁⟩ := h.exists_of_mul
  refine ⟨Λ₁, h₁, fun Λ₂ h₂ ↦ ?_⟩
  clear h
  induction hm : (diagonalRootBase.{v} n).iwahoriWeylLength
    (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) y) generalizing x y Λ₁ Λ₂ with
  | zero =>
    exact (hasChainPosition_inv_iff.2 h₂.2).eq_of_length_eq_zero
      (hasChainPosition_inv_iff.2 h₁.2)
      (by rw [map_inv, RootPairing.Base.iwahoriWeylLength_inv, hm])
  | succ m ih =>
    -- Write `y = u y'` with `u = τ s`, `ℓ(τ) = 0`, an adjacent transposition `s` and `ℓ(u) = 1`.
    obtain ⟨τ, k, y, hτ, rfl, hu, hy, hxu, hxuy⟩ :=
      exists_eq_mul_affineSimpleReflection_some_mul_of_length_mul_eq hxy
        (by rw [hm]; exact m.succ_ne_zero)
    obtain ⟨N₁, hN₁, hN₁'⟩ := h₁.2.exists_of_mul
    obtain ⟨N₂, hN₂, hN₂'⟩ := h₂.2.exists_of_mul
    obtain rfl : N₂ = N₁ := ih (by omega)
      N₁ ⟨h₁.1.mul_of_length_mul_eq hN₁ (by omega), hN₁'⟩
      N₂ ⟨h₂.1.mul_of_length_mul_eq hN₂ (by omega), hN₂'⟩ (by omega)
    exact h₂.1.eq_of_length_mul_eq_add_one hN₂ h₁.1 hN₁ hτ (by omega)

/-- If `Λ` and `Λ'` are in a relative position `x` of length zero, then `Λ` and `Λ''` are in
relative position `x y` exactly when `Λ'` and `Λ''` are in relative position `y`. -/
theorem HasChainPosition.mul_iff_of_length_eq_zero (h : HasChainPosition hξ x Λ Λ')
    (hx : (diagonalRootBase.{v} n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x) = 0) :
    HasChainPosition hξ (x * y) Λ Λ'' ↔ HasChainPosition hξ y Λ' Λ'' := by
  have hmul {x z} (hx : (diagonalRootBase.{v} n).iwahoriWeylLength
      (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x) = 0) :
      (diagonalRootBase.{v} n).iwahoriWeylLength
          (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) (x * z)) =
        (diagonalRootBase.{v} n).iwahoriWeylLength
            (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) x) +
          (diagonalRootBase.{v} n).iwahoriWeylLength
            (diagonalExtendedAffineWeylGroupMulEquiv (n + 1) z) := by
    rw [map_mul, RootPairing.Base.iwahoriWeylLength_mul_of_left_eq_zero _ hx, hx, zero_add]
  refine ⟨fun h' ↦ ?_, fun h' ↦ h.mul_of_length_mul_eq h' (hmul hx)⟩
  simpa using (hasChainPosition_inv_iff.2 h).mul_of_length_mul_eq h'
    (hmul (by rwa [map_inv, RootPairing.Base.iwahoriWeylLength_inv]))

end TauCeti.ProjectiveLattice
