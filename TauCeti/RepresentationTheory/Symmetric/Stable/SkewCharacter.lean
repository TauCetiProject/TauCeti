/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.BorderStrip

/-!
# Skew characters and the characters of the symmetric groups

The skew character `χ^(λ/μ)(a)` is the signed count of the border-strip tableaux of shape `λ/μ` and
type `a` (`TauCeti.skewCharacter`). For `μ = ∅` it is the value of the character of the Specht
module of shape `λ` on the permutations whose cycle lengths, in any order, are `a`: this is the
Murnaghan–Nakayama rule in closed form, as a sum over border-strip tableaux. For general `μ` the
skew characters are combinations of Specht characters, with the Littlewood–Richardson coefficients
as multiplicities,

`χ^(λ/μ)(ρ) = ∑_ν c^λ_(μν) χ^ν(ρ)`.

They are also the power-sum coordinates of the skew Schur functions: over a `ℚ`-algebra,
`s_(λ/μ) = ∑_ρ z_ρ⁻¹ χ^(λ/μ)(ρ) p_ρ`, where `z_ρ` is the order of the centralizer of a permutation
of cycle type `ρ`.

All three follow from `χ^(λ/μ)(ρ) = ⟨p_ρ, s_(λ/μ)⟩`
(`TauCeti.SymmetricFunction.hallInner_of_stablePsumPart_skewSchur`).

## Main statements

* `TauCeti.skewCharacter_eq_sum_natCard_lrTableau_mul_spechtCharValue`: skew characters in terms of
  Specht characters.
* `TauCeti.skewCharacter_bot_eq_spechtCharValue`: the Murnaghan–Nakayama rule as a sum over
  border-strip tableaux.
* `TauCeti.SymmetricFunction.skewSchur_eq_sum_smul_of_stablePsumPart`: the power-sum expansion of a
  skew Schur function.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 7.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Section 7.17.
* [B. E. Sagan, *The Symmetric Group*][sagan2001], Chapter 4.
-/

public section

namespace TauCeti

open DirectSum YoungDiagram SymmetricFunction

/-- **The Murnaghan–Nakayama rule as a sum over border-strip tableaux**: the skew character of the
straight shape `λ` at the parts of `ρ`, listed in any order, is the value of the character of the
Specht module of shape `λ` on the permutations of cycle type `ρ`. -/
theorem skewCharacter_bot_eq_spechtCharValue {n : ℕ} (lam ρ : n.Partition) {a : List ℕ}
    (ha : (a : Multiset ℕ) = ρ.parts) :
    skewCharacter ⊥ (ofPartition lam) a = spechtCharValue lam ρ := by
  have h := hallInner_of_stablePsumPart_skewSchur ℤ ⊥ (ofPartition lam) ρ ha
  rw [skewSchur_bot, of_stableSchur_shapePartition_ofPartition, hallInner_of_of,
    stableHallInner_stablePsumPart_stableSchur] at h
  simpa using h.symm

/-- **Skew characters in terms of Specht characters**: if the list `a` consists of the parts of a
partition `ρ` of `n` in any order, then `χ^(λ/μ)(a) = ∑_ν c^λ_(μν) χ^ν(ρ)`, the sum running over the
partitions `ν` of `n`, with the Littlewood–Richardson coefficient
`c^λ_(μν) = Nat.card (LRTableau μ λ ν)`. Both sides are `0` unless `n + |μ| = |λ|`. -/
theorem skewCharacter_eq_sum_natCard_lrTableau_mul_spechtCharValue {n : ℕ}
    (inner outer : YoungDiagram) (ρ : n.Partition) {a : List ℕ}
    (ha : (a : Multiset ℕ) = ρ.parts) :
    skewCharacter inner outer a =
      ∑ ν : n.Partition,
        (Nat.card (LRTableau inner outer (ofPartition ν)) : ℤ) * spechtCharValue ν ρ := by
  by_cases hn : n + inner.card = outer.card
  · have h := hallInner_of_stablePsumPart_skewSchur ℤ inner outer ρ ha
    simp only [skewSchur_eq_sum_natCard_lrTableau hn, map_sum, map_nsmul, hallInner_of_of,
      stableHallInner_stablePsumPart_stableSchur] at h
    simpa using h.symm
  · have hsum : a.sum = n := by rw [← Multiset.sum_coe, ha, ρ.parts_sum]
    rw [skewCharacter_eq_zero_of_card_ne (by omega)]
    refine (Finset.sum_eq_zero fun ν _ ↦ ?_).symm
    have := isEmpty_lrTableau_of_card_ne (inner := inner) (outer := outer) (μ := ofPartition ν)
      (by rw [card_ofPartition]; omega)
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]

/-- **The power-sum expansion of a skew Schur function**: over a `ℚ`-algebra, if `n + |μ| = |λ|`,
then `s_(λ/μ) = ∑_ρ z_ρ⁻¹ χ^(λ/μ)(ρ) p_ρ`, the sum running over the partitions `ρ` of `n`. -/
theorem SymmetricFunction.skewSchur_eq_sum_smul_of_stablePsumPart {R : Type*} [CommRing R]
    [Algebra ℚ R] {n : ℕ} {inner outer : YoungDiagram} (hn : n + inner.card = outer.card) :
    skewSchur R inner outer =
      ∑ ρ : n.Partition,
        (algebraMap ℚ R (zPart ρ : ℚ)⁻¹ * skewCharacter inner outer ρ.parts.toList) •
          of _ n (stablePsumPart R ρ) := by
  have hρ (ρ : n.Partition) : stableHallInner R n (skewSchur R inner outer n) (stablePsumPart R ρ) =
      skewCharacter inner outer ρ.parts.toList := by
    rw [stableHallInner_comm, ← hallInner_of_left,
      hallInner_of_stablePsumPart_skewSchur R inner outer ρ (Multiset.coe_toList _)]
  conv_lhs => rw [← of_skewSchur_apply hn, eq_sum_smul_stablePsumPart (skewSchur R inner outer n)]
  simp only [hρ, map_sum, ← lof_eq_of R, map_smul]

end TauCeti
