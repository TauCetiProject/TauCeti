/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Multiplicity
public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality
import Mathlib.Data.Nat.Factorial.NatCast
import TauCeti.LinearAlgebra.Matrix.Cholesky.Unitriangular
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.PowerSum
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HsymmPart

/-!
# Young's rule

Over `ℚ`, the Young permutation module `M^ν` of a partition `ν` of `n`, the permutation
representation of `Sₙ` on the `ν`-tabloids, decomposes into Specht modules according to the
Kostka numbers: the multiplicity of `S^λ` in `M^ν` is the number `K_{λν}` of semistandard
tableaux of shape `λ` and content `ν`. This is **Young's rule**
(`TauCeti.spechtMultiplicity_eq_kostkaNumber`).

The character identities hold over every commutative ring, with `ψ^ν` the character of `M^ν`
over that ring and `χ^λ` the ordinary integer Specht character cast into it:

* `TauCeti.sum_spechtChar_mul_char_permutationModule`: `∑_π χ^λ(π) ψ^ν(π) = n! K_{λν}`;
* `TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar`: `ψ^ν = ∑_λ K_{λν} χ^λ`.

## The argument

Over `ℚ`, write `m_{λν} = ⟨χ^λ, ψ^ν⟩` for the multiplicities. Both `m` and `K` are unitriangular
for the dominance order: `K_{λν}` vanishes unless `λ` dominates `ν` and `K_{νν} = 1`
(`TauCeti.kostkaNumber_eq_zero_of_not_dominates`, `TauCeti.kostkaNumber_self`), and the same holds
for `m` (`TauCeti.spechtMultiplicity_eq_zero_of_not_dominates`, `TauCeti.spechtMultiplicity_self`).
They also have the same Gram matrix. Expanding `ψ^ν` and `ψ^ξ` in the Specht characters
(`IsUnit.eq_sum_spechtChar`) gives `∑_λ m_{λν} m_{λξ} = ⟨ψ^ν, ψ^ξ⟩`. On the other side,
`∑_π ψ^ν(π) p_{ρ(π)} = n! h_ν` (`TauCeti.sum_card_fixedPoints_smul_psumPart_partition`), whose
coefficient at the monomial of `ξ` is `n! ⟨ψ^ν, ψ^ξ⟩` on the left and, by
`h_ν = ∑_μ K_{μν} s_μ`, `n! ∑_μ K_{μν} K_{μξ}` on the right
(`TauCeti.sum_char_permutationModule_mul_char_permutationModule`). A unitriangular matrix is
determined by its Gram matrix (`Matrix.transpose_mul_self_inj`), so `m = K`.

The permutation character counts fixed tabloids (`TauCeti.char_permutationModule`), so the
expansion of `ψ^ν` descends to `ℤ` and hence holds over any commutative ring. Integral row
orthogonality (`TauCeti.sum_perm_spechtChar_mul_spechtChar`) then gives the unnormalized pairing
without dividing by `n!`.

## Main results

* `TauCeti.sum_char_permutationModule_mul_char_permutationModule`: **`∑_π ψ^ν(π) ψ^ξ(π)` is
  `n! ∑_μ K_{μν} K_{μξ}`**.
* `TauCeti.sum_spechtChar_shapePartition_mul_char_permutationModule`: the unnormalized pairing of
  a diagram's Specht character with a permutation character is `n!` times the Specht multiplicity.
* `TauCeti.sum_spechtChar_mul_char_permutationModule`: **`∑_π χ^λ(π) ψ^ν(π) = n! K_{λν}`**.
* `TauCeti.spechtMultiplicity_eq_kostkaNumber`: **Young's rule**, the Specht multiplicity in a
  Young permutation module is a Kostka number.
* `TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar`: **`ψ^ν = ∑_λ K_{λν} χ^λ`**.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 14.
* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Sections 6 and 7.
* B. E. Sagan, *The Symmetric Group*, 2nd ed. (2001), Section 2.11.
-/

public section

namespace TauCeti

open Equiv MvPolynomial

variable {n : ℕ}

/-- **The inner product of two permutation characters**: `∑_π ψ^ν(π) ψ^ξ(π) = n! ∑_μ K_{μν} K_{μξ}`.
Both sides are the coefficient of the monomial of `ξ` in `∑_π ψ^ν(π) p_{ρ(π)} = n! h_ν`,
read on the left through the monomial expansion of the power sums and on the right through the
Schur expansion `h_ν = ∑_μ K_{μν} s_μ`. -/
theorem sum_char_permutationModule_mul_char_permutationModule (ν ξ : n.Partition) :
    ∑ π : Perm (Fin n),
        (permutationModule (R := ℚ) ν).ρ.character π * (permutationModule (R := ℚ)
          ξ).ρ.character π =
      n.factorial * ∑ μ : n.Partition, (kostkaNumber μ ν * kostkaNumber μ ξ : ℚ) := by
  -- a partition of `n` has at most `n` parts, so `n` letters record its sorted monomial
  have hξ : ξ.parts.card ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact ξ.card_parts_le
  have key := congrArg (fun p : MvPolynomial (Fin n) ℚ => p.coeff (partWeight (Fin n) ξ))
    (sum_card_fixedPoints_smul_psumPart_partition (σ := Fin n) ℚ ν)
  simp only [← Nat.cast_smul_eq_nsmul ℚ, coeff_sum, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, coeff_partWeight_psumPart_partition ℚ _ ξ hξ,
    coeff_hsymmPart_partWeight ν ξ (by rwa [YoungDiagram.colLen_zero_ofPartition])] at key
  rw [← key]
  exact Finset.sum_congr rfl fun π _ => by rw [char_permutationModule, char_permutationModule]

/-- **The pairing of a Specht character with a permutation character is the Specht
multiplicity**: for a Young diagram `D` and a partition `μ` of its size,
`∑_π χ^{D}(π) ψ^μ(π) = |D|! · m`, where `m = TauCeti.spechtMultiplicity D μ` is the dimension of
the space of intertwiners from the Specht module of `D` to `M^μ`. -/
theorem sum_spechtChar_shapePartition_mul_char_permutationModule (D : YoungDiagram)
    (μ : D.card.Partition) :
    ∑ π, (spechtChar (shapePartition D) π : ℚ) * (permutationModule (R := ℚ) μ).ρ.character π =
      D.card.factorial * spechtMultiplicity D μ := by
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank
    (spechtSubrepresentation (R := ℚ) D).toRepresentation (permutationModule (R := ℚ) μ).ρ
  rw [← spechtMultiplicity_def, Nat.card_perm, Nat.card_fin] at h
  have hfac : (D.card.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [← h, mul_inv_cancel_left₀ hfac]
  -- a permutation is conjugate to its inverse, so the Specht character does not see the inverse
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [mul_comm, ← spechtChar_shapePartition, spechtChar_eq_of_isConj _
    (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv π).symm)]

/-- The pairing of `χ^λ` with `ψ^ν` vanishes unless `λ` dominates `ν`: this is the vanishing of the
Specht multiplicity outside the dominance cone. -/
private theorem sum_spechtChar_mul_char_permutationModule_eq_zero {l ν : n.Partition}
    (h : ¬l.Dominates ν) :
    ∑ π, (spechtChar l π : ℚ) * (permutationModule (R := ℚ) ν).ρ.character π = 0 := by
  obtain ⟨D, hc, rfl⟩ : ∃ (D : YoungDiagram) (hc : D.card = n), D.toPartition hc = l :=
    ⟨_, _, YoungDiagram.toPartition_ofPartition (p := l)⟩
  subst hc
  rw [toPartition_eq_shapePartition] at h ⊢
  rw [sum_spechtChar_shapePartition_mul_char_permutationModule,
    spechtMultiplicity_eq_zero_of_not_dominates ν h, Nat.cast_zero, mul_zero]

/-- The pairing of `χ^λ` with `ψ^λ` is `1`, up to the factor `n!`: this is the diagonal Specht
multiplicity. -/
private theorem sum_spechtChar_mul_char_permutationModule_self (l : n.Partition) :
    ∑ π, (spechtChar l π : ℚ) * (permutationModule (R := ℚ) l).ρ.character π = n.factorial := by
  obtain ⟨D, hc, rfl⟩ : ∃ (D : YoungDiagram) (hc : D.card = n), D.toPartition hc = l :=
    ⟨_, _, YoungDiagram.toPartition_ofPartition (p := l)⟩
  subst hc
  rw [toPartition_eq_shapePartition, sum_spechtChar_shapePartition_mul_char_permutationModule,
    spechtMultiplicity_self, Nat.cast_one, mul_one]

open scoped DominanceOrder in
/-- The coefficient of `χ^λ` in the rational character expansion of `ψ^ν` is `K_{λν}`. -/
private theorem inv_factorial_mul_sum_char_permutationModule_mul_spechtChar (l ν : n.Partition) :
    (n.factorial : ℚ)⁻¹ * ∑ π, (permutationModule (R := ℚ) ν).ρ.character π * spechtChar l π =
      kostkaNumber l ν := by
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  -- the matrix of multiplicities `m_{λν} = ⟨χ^λ, ψ^ν⟩` and the Kostka matrix
  let U : Matrix n.Partition n.Partition ℚ := Matrix.of fun l ν =>
    (n.factorial : ℚ)⁻¹ * ∑ π, (permutationModule (R := ℚ) ν).ρ.character π * spechtChar l π
  let V : Matrix n.Partition n.Partition ℚ := Matrix.of fun l ν => (kostkaNumber l ν : ℚ)
  have hU : ∀ l ν : n.Partition, ∑ π, (spechtChar l π : ℚ) * (permutationModule (R := ℚ)
    ν).ρ.character π =
      n.factorial * U l ν := fun l ν => by
    simp only [U, Matrix.of_apply, mul_inv_cancel_left₀ hfac, mul_comm]
  have hUV : U = V := by
    refine (Matrix.transpose_mul_self_inj (fun l ν h => ?_) (fun l ν h => ?_) (fun l => ?_)
      (fun l => ?_)).1 ?_
    · rw [DominanceOrder.partition_le_iff]
      by_contra hd
      exact h (by rw [← mul_right_inj' hfac, ← hU, mul_zero,
        sum_spechtChar_mul_char_permutationModule_eq_zero hd])
    · rw [DominanceOrder.partition_le_iff]
      by_contra hd
      exact h (by simp [V, kostkaNumber_eq_zero_of_not_dominates hd])
    · rw [← mul_right_inj' hfac, ← hU, sum_spechtChar_mul_char_permutationModule_self, mul_one]
    · simp [V, kostkaNumber_self]
    · -- the Gram matrices agree: both are `⟨ψ^ν, ψ^ξ⟩`
      ext ν ξ
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have hE : ∀ π, ∑ l, U l ν * spechtChar l π = (permutationModule (R := ℚ) ν).ρ.character π :=
        fun π => by
          simpa only [U, Matrix.of_apply, ClassFunction.ofCharacter_apply,
            Ring.inverse_eq_inv] using (hfac.isUnit.eq_sum_spechtChar
              (ClassFunction.ofCharacter (permutationModule (R := ℚ) ν).ρ) π).symm
      have hL : ∑ l, U l ν * U l ξ = (n.factorial : ℚ)⁻¹ * ∑ π,
          (permutationModule (R := ℚ) ν).ρ.character π * (permutationModule (R := ℚ)
            ξ).ρ.character π := by
        have hUξ : ∀ l, U l ξ = (n.factorial : ℚ)⁻¹ *
            ∑ π, (permutationModule (R := ℚ) ξ).ρ.character π * spechtChar l π := fun l => rfl
        simp_rw [hUξ, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [← hE π, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hL, sum_char_permutationModule_mul_char_permutationModule, inv_mul_cancel_left₀ hfac]
      rfl
  exact congr($hUV l ν)

/-- **Young's rule**: the multiplicity of the Specht module `S^λ` in the Young permutation module
`M^μ` over `ℚ`, the dimension of the space of intertwiners `TauCeti.spechtMultiplicity λ μ`, is
the Kostka number `K_{λμ}`, the number of semistandard tableaux of shape `λ` and content `μ`. -/
theorem spechtMultiplicity_eq_kostkaNumber (lam : YoungDiagram) (μ : lam.card.Partition) :
    spechtMultiplicity lam μ = kostkaNumber (shapePartition lam) μ := by
  have h := inv_factorial_mul_sum_char_permutationModule_mul_spechtChar (shapePartition lam) μ
  rw [Finset.sum_congr rfl fun π _ => mul_comm _ _,
    sum_spechtChar_shapePartition_mul_char_permutationModule,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr lam.card.factorial_ne_zero)] at h
  exact_mod_cast h

variable {R : Type*} [CommRing R]

/-- **Young's rule, on characters**: over any commutative ring the permutation character of
`M^ν` is `ψ^ν = ∑_λ K_{λν} χ^λ`, with the ordinary integer characters `χ^λ` cast into `R`. -/
theorem char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar (ν : n.Partition)
    (σ : Perm (Fin n)) :
    (permutationModule (R := R) ν).ρ.character σ =
      ∑ l : n.Partition, (kostkaNumber l ν : R) * spechtChar l σ := by
  have h : (permutationModule (R := ℚ) ν).ρ.character σ =
      ∑ l : n.Partition, (kostkaNumber l ν : ℚ) * spechtChar l σ := by
    simpa only [ClassFunction.ofCharacter_apply, Ring.inverse_eq_inv,
      inv_factorial_mul_sum_char_permutationModule_mul_spechtChar] using
      (IsUnit.natCast_factorial_of_algebra ℚ (A := ℚ) n).eq_sum_spechtChar
        (ClassFunction.ofCharacter (permutationModule (R := ℚ) ν).ρ) σ
  rw [char_permutationModule] at h ⊢
  norm_cast at h
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] using congrArg (Int.cast : ℤ → R) h

/-- **Young's rule, as an unnormalized character pairing**: `∑_π χ^λ(π) ψ^ν(π) = n! K_{λν}`.
This identity holds even when `n!` vanishes in `R`. -/
theorem sum_spechtChar_mul_char_permutationModule (l ν : n.Partition) :
    ∑ π, (spechtChar l π : R) * (permutationModule (R := R) ν).ρ.character π =
      (n.factorial : R) * kostkaNumber l ν := by
  have horth (μ : n.Partition) := congrArg (Int.cast : ℤ → R)
    (sum_perm_spechtChar_mul_spechtChar l μ)
  push_cast at horth
  conv_lhs =>
    enter [2, π]
    rw [char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar, Finset.mul_sum]
    enter [2, μ]
    rw [mul_left_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, horth, mul_ite, mul_zero]
  simp [mul_comm]

end TauCeti
