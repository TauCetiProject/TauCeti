/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.Kronecker.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Schur

/-!
# The internal product with products of complete and elementary symmetric functions

The internal product `f ∗ g` of symmetric functions (`TauCeti.SymmetricFunction.internalMul`)
distributes over the ordinary product along the comultiplication, and for `u` homogeneous of degree
`n` this reads `(u x) ∗ y = ∑_(μ ⊢ n) (u ∗ s_μ) (x ∗ s_μ^⊥ y)`
(`TauCeti.SymmetricFunction.internalMul_of_mul`), with `s_μ^⊥` the skewing operator of `s_μ`. Since
`hₙ` is the unit of the internal product in degree `n` and `eₙ` acts as the involution `ω`, taking
`u = hₙ` or `u = eₙ` removes the first internal product:

`(hₙ x) ∗ y = ∑_(μ ⊢ n) s_μ (x ∗ s_μ^⊥ y)` and `(eₙ x) ∗ y = ∑_(μ ⊢ n) s_(μᵗ) (x ∗ s_μ^⊥ y)`.

In particular `(h_m h_n) ∗ s_λ = ∑_(μ ⊢ m) s_μ s_(λ/μ)` for a diagram `λ` with `m + n` cells.

The Schur function of the partition `(a + 1, 1)` is `h_(a+1) h_1 - h_(a+2)`, so on the symmetric
functions `f` of degree `a + 2` its internal product is `s_((a+1,1)) ∗ f = h_1 (h_1^⊥ f) - f`: on a
Schur function `s_λ` it erases a corner of `λ` and adds a cell back in all possible ways, and
subtracts `s_λ`. Hence the Kronecker coefficients with one argument `(a + 1, 1)` are explicit:
`g(μ, μ, (a+1,1))` is the number of corners of `μ` minus `1`, and for `μ ≠ ν` the coefficient
`g(μ, ν, (a+1,1))` is `1` when the diagrams of `μ` and `ν` differ by moving one cell, and `0`
otherwise. These are the multiplicities of the Specht module `S^ν` in the tensor product of `S^μ`
with the Specht module of `(a + 1, 1)` (`Nat.Partition.kroneckerCoeff_eq_finrank_tensor_hom`).

## Main results

* `TauCeti.SymmetricFunction.internalMul_of_stableHsymm_mul`,
  `TauCeti.SymmetricFunction.internalMul_of_stableEsymm_mul`: the internal product with `hₙ x` and
  with `eₙ x`; `TauCeti.SymmetricFunction.internalMul_of_stableHsymm_one_mul`:
  `(h_1 x) ∗ y = h_1 (x ∗ h_1^⊥ y)`.
* `TauCeti.SymmetricFunction.internalMul_of_stableHsymm_mul_of_stableHsymm_of_stableSchur`:
  `(h_m h_n) ∗ s_λ = ∑_(μ ⊢ m) s_μ s_(λ/μ)`.
* `TauCeti.SymmetricFunction.internalMul_of_stableSchur_singletonSecondRow`:
  `s_((a+1,1)) ∗ f = h_1 (h_1^⊥ f) - f` for `f` of degree `a + 2`;
  `TauCeti.SymmetricFunction.internalMul_of_stableSchur_singletonSecondRow_of_stableSchur`: for
  `f = s_μ` this is `∑_c h_1 s_(μ - c) - s_μ`, over the corners `c` of `μ`.
* `Nat.Partition.kroneckerCoeff_singletonSecondRow_self`,
  `Nat.Partition.kroneckerCoeff_singletonSecondRow_of_ne`: the Kronecker coefficients
  `g(μ, ν, (a+1,1))`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 7: the internal product and the Kronecker coefficients.
* D. E. Littlewood, *The Kronecker product of symmetric group representations*, Journal of the
  London Mathematical Society 31 (1956): the internal product with an ordinary product.
* A. M. Garsia and J. Remmel, *Shuffles of permutations and the Kronecker product*, Graphs and
  Combinatorics 1 (1985): the internal product with products of complete symmetric functions.
-/

public section

open DirectSum YoungDiagram

namespace TauCeti

namespace SymmetricFunction

variable {R : Type*} [CommRing R]

/-- **The internal product with `hₙ x`**: `(hₙ x) ∗ y = ∑_μ s_μ (x ∗ s_μ^⊥ y)`, the sum over the
partitions `μ` of `n`, since `hₙ` is the unit of the internal product in degree `n`. -/
theorem internalMul_of_stableHsymm_mul (n : ℕ) (x y : SymmetricFunction R) :
    internalMul R (of _ n (stableHsymm R n) * x) y = ∑ μ : n.Partition,
      of _ n (stableSchur R μ) * internalMul R x (skew R (of _ n (stableSchur R μ)) y) := by
  simp [internalMul_of_mul]

/-- **The internal product with `eₙ x`**: `(eₙ x) ∗ y = ∑_μ s_(μᵗ) (x ∗ s_μ^⊥ y)`, the sum over the
partitions `μ` of `n`, since `eₙ` acts on the symmetric functions of degree `n` as `ω`. -/
theorem internalMul_of_stableEsymm_mul (n : ℕ) (x y : SymmetricFunction R) :
    internalMul R (of _ n (stableEsymm R n) * x) y = ∑ μ : n.Partition,
      of _ n (stableSchur R μ.conjugate) *
        internalMul R x (skew R (of _ n (stableSchur R μ)) y) := by
  simp [internalMul_of_mul]

/-- **The internal product with `h_1 x`**: `(h_1 x) ∗ y = h_1 (x ∗ h_1^⊥ y)`. -/
theorem internalMul_of_stableHsymm_one_mul (x y : SymmetricFunction R) :
    internalMul R (of _ 1 (stableHsymm R 1) * x) y =
      of _ 1 (stableHsymm R 1) * internalMul R x (skew R (of _ 1 (stableHsymm R 1)) y) := by
  rw [internalMul_of_stableHsymm_mul, Fintype.sum_unique,
    Subsingleton.elim default (Nat.Partition.indiscrete 1), stableSchur_indiscrete]

/-- **The internal product of a Schur function with `h_m h_n`**: for a diagram `λ` with `m + n`
cells, `(h_m h_n) ∗ s_λ = ∑_μ s_μ s_(λ/μ)`, the sum over the partitions `μ` of `m`. -/
theorem internalMul_of_stableHsymm_mul_of_stableHsymm_of_stableSchur {m n : ℕ}
    (outer : YoungDiagram) (h : m + n = outer.card) :
    internalMul R (of _ m (stableHsymm R m) * of _ n (stableHsymm R n))
        (of _ outer.card (stableSchur R (shapePartition outer))) =
      ∑ μ : m.Partition, of _ m (stableSchur R μ) * skewSchur R (ofPartition μ) outer := by
  rw [internalMul_of_stableHsymm_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [internalMul_of_stableHsymm, ← of_stableSchur_shapePartition_ofPartition μ, ← skewSchur_def,
    of_skewSchur_apply (by rw [card_ofPartition]; omega)]

/-- **The internal product with the Schur function of `(a + 1, 1)`**: for `f` of degree `a + 2`,
`s_((a+1,1)) ∗ f = h_1 (h_1^⊥ f) - f`. -/
theorem internalMul_of_stableSchur_singletonSecondRow (a : ℕ)
    (f : stableSymmetricSubmodule R (a + 2)) :
    internalMul R (of _ (a + 2) (stableSchur R (Nat.Partition.singletonSecondRow a)))
        (of _ (a + 2) f) =
      of _ 1 (stableHsymm R 1) * skew R (of _ 1 (stableHsymm R 1)) (of _ (a + 2) f) -
        of _ (a + 2) f := by
  have h : of _ (a + 1) (skew R (of _ 1 (stableHsymm R 1)) (of _ (a + 2) f) (a + 1)) =
      skew R (of _ 1 (stableHsymm R 1)) (of _ (a + 2) f) :=
    of_skew_of_of_apply (stableHsymm R 1) f
  rw [of_stableSchur_singletonSecondRow_eq_hsymm, mul_comm, map_sub, LinearMap.sub_apply,
    internalMul_of_stableHsymm_one_mul, internalMul_of_stableHsymm, internalMul_of_stableHsymm,
    of_eq_same, h]

/-- **The internal product of a Schur function with that of `(a + 1, 1)`**: for a partition `μ` of
`a + 2`, `s_((a+1,1)) ∗ s_μ = ∑_c h_1 s_(μ - c) - s_μ`, the sum over the corners `c` of the diagram
of `μ`, where `μ - c` is the diagram with the cell `c` erased. -/
theorem internalMul_of_stableSchur_singletonSecondRow_of_stableSchur {a : ℕ}
    (μ : (a + 2).Partition) :
    internalMul R (of _ (a + 2) (stableSchur R (Nat.Partition.singletonSecondRow a)))
        (of _ (a + 2) (stableSchur R μ)) =
      ∑ c ∈ (ofPartition μ).corners, of _ 1 (stableHsymm R 1) *
          of _ ((ofPartition μ).erase c).card
            (stableSchur R (shapePartition ((ofPartition μ).erase c))) -
        of _ (a + 2) (stableSchur R μ) := by
  rw [internalMul_of_stableSchur_singletonSecondRow,
    ← of_stableSchur_shapePartition_ofPartition μ, skew_of_stableHsymm_one_apply_of_stableSchur,
    Finset.mul_sum]

end SymmetricFunction

end TauCeti

/-! ### Kronecker coefficients -/

namespace Nat.Partition

open TauCeti TauCeti.SymmetricFunction
open TauCeti.Nat.Partition (singletonSecondRow)

variable {a : ℕ}

/-- The Kronecker coefficient `g(μ, ν, (a+1,1))` is `⟨h_1^⊥ s_μ, h_1^⊥ s_ν⟩ - δ_(μν)`. -/
private theorem kroneckerCoeff_singletonSecondRow_eq (μ ν : (a + 2).Partition) :
    μ.kroneckerCoeff ν (singletonSecondRow a) =
      SymmetricFunction.hallInner ℤ
        (skew ℤ (of _ 1 (stableHsymm ℤ 1)) (of _ (a + 2) (stableSchur ℤ μ)))
        (skew ℤ (of _ 1 (stableHsymm ℤ 1)) (of _ (a + 2) (stableSchur ℤ ν))) -
          if μ = ν then 1 else 0 := by
  have hadj (x y z : SymmetricFunction ℤ) :
      SymmetricFunction.hallInner ℤ (x * y) z = SymmetricFunction.hallInner ℤ y (skew ℤ x z) := by
    rw [SymmetricFunction.hallInner_comm, ← hallInner_skew, SymmetricFunction.hallInner_comm]
  rw [kroneckerCoeff_rotate, kroneckerCoeff_rotate, kroneckerCoeff_def,
    internalMul_of_stableSchur_singletonSecondRow, map_sub, LinearMap.sub_apply, hadj,
    hallInner_of_of, stableHallInner_stableSchur]

/-- **The Kronecker coefficient `g(μ, μ, (a+1,1))`** is the number of corners of the Young diagram
of `μ` minus `1`. -/
@[simp]
theorem kroneckerCoeff_singletonSecondRow_self (μ : (a + 2).Partition) :
    μ.kroneckerCoeff μ (singletonSecondRow a) = (ofPartition μ).corners.card - 1 := by
  rw [kroneckerCoeff_singletonSecondRow_eq, ← of_stableSchur_shapePartition_ofPartition,
    hallInner_skew_of_stableHsymm_one_self, ite_eq_left rfl]

/-- **The Kronecker coefficient `g(μ, ν, (a+1,1))` for `μ ≠ ν`** is `1` when the Young diagrams of
`μ` and `ν` differ by moving one cell, that is when their intersection has `a + 1` cells, and `0`
otherwise. -/
theorem kroneckerCoeff_singletonSecondRow_of_ne {μ ν : (a + 2).Partition} (hne : μ ≠ ν) :
    μ.kroneckerCoeff ν (singletonSecondRow a) =
      if (ofPartition μ ⊓ ofPartition ν).card = a + 1 then 1 else 0 := by
  rw [kroneckerCoeff_singletonSecondRow_eq, ← of_stableSchur_shapePartition_ofPartition μ,
    ← of_stableSchur_shapePartition_ofPartition ν, hallInner_skew_of_stableHsymm_one_of_ne
    (ofPartition_injective.ne hne) (by simp), ite_eq_right hne, sub_zero, card_ofPartition]
  exact if_congr (by omega) rfl rfl

end Nat.Partition
