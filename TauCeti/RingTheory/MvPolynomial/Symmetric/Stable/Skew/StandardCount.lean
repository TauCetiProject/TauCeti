/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.ExponentialSpecialization
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Schur
import TauCeti.Combinatorics.Young.Determinant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.JacobiTrudi

/-!
# The number of standard skew tableaux

For Young diagrams `μ ≤ λ` with `N = |λ| - |μ|`, let `f^(λ/μ)` be the number of standard tableaux
of skew shape `λ/μ`, the cardinality of `TauCeti.SkewStandardYoungTableau μ λ`. **Aitken's
formula** computes it as a determinant of any size `l` at least the number of rows of `λ`:

`f^(λ/μ) = N! det (1 / (λᵢ - μⱼ - i + j)!)_(0 ≤ i, j < l)`,

where `λᵢ`, `μⱼ` are the row lengths and `1 / k!` is read as `0` for `k < 0`
(`TauCeti.SkewStandardYoungTableau.card_eq_factorial_mul_det`).

The formula is the skew Jacobi--Trudi identity `s_(λ/μ) = det (h_(λᵢ - μⱼ - i + j))` read through
the exponential specialization `ex`, which sends `h_k` to `tᵏ / k!`. On a skew Schur function it
takes the value `ex(s_(λ/μ)) = f^(λ/μ) tᴺ / N!`
(`YoungDiagram.exponentialSpecialization_skewSchur`): the squarefree coefficient of
degree `n` is the pairing with `h_1ⁿ` for the Hall inner product
(`TauCeti.SymmetricFunction.hallInner_of_stableHsymm_one_pow_right`), and the pairing of
`s_(λ/μ)` with `h_1ᴺ` counts the standard tableaux of shape `λ/μ`.

The same pairing applied to the Littlewood–Richardson expansion `s_(λ/μ) = ∑_ν c^λ_(μν) s_ν`
counts the standard tableaux of shape `λ/μ` by Littlewood–Richardson coefficients,

`f^(λ/μ) = ∑_ν c^λ_(μν) f^ν`,

the sum running over the partitions `ν` of `N`
(`TauCeti.SkewStandardYoungTableau.card_eq_sum_natCard_lrTableau_mul_standardCount`). For example,
`(2, 1) / (1)` has two standard tableaux, and `c^((2,1))_((1),(2)) = c^((2,1))_((1),(1,1)) = 1`,
with `f^((2)) = f^((1,1)) = 1`.

## Main results

* `YoungDiagram.squarefreeCoeff_skewSchur`: `sf_N(s_(λ/μ)) = f^(λ/μ)`.
* `YoungDiagram.exponentialSpecialization_skewSchur`:
  `ex(s_(λ/μ)) = f^(λ/μ) tᴺ / N!`.
* `TauCeti.SkewStandardYoungTableau.card_eq_factorial_mul_det`: **Aitken's formula**.
* `TauCeti.SkewStandardYoungTableau.card_eq_sum_natCard_lrTableau_mul_standardCount`:
  `f^(λ/μ) = ∑_ν c^λ_(μν) f^ν`.

## References

* A. C. Aitken, *The monomial expansion of determinantal symmetric functions*, Proceedings of the
  Royal Society of Edinburgh, Section A, 61 (1943), 300--310.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Proposition 7.8.4 for the exponential specialization, Corollary 7.16.3 for the determinant, and
  Appendix 1 (by S. Fomin), §A1.3, for the count by Littlewood–Richardson coefficients.
* C. Defant, `AxiomMath/EnumerativeCombinatorics`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/SymmetricFunction/JacobiTrudi/SkewSYTCount.lean`: the Lean theorems
  `ex1_skewSchurFun`, `ex1_hsymmInt` and `numSkewSYT_eq_factorial_mul_det`, whose derivation from
  the skew Jacobi--Trudi identity is followed here.
-/

public section

open DirectSum TauCeti TauCeti.SymmetricFunction

namespace YoungDiagram

/-- **The squarefree coefficient of a skew Schur function counts the standard skew tableaux**:
`sf_N(s_(λ/μ)) = f^(λ/μ)` for `N = |λ| - |μ|`. Both sides vanish unless `μ ≤ λ`. -/
@[simp]
theorem squarefreeCoeff_skewSchur {R : Type*} [CommRing R] (inner outer : YoungDiagram) :
    squarefreeCoeff R (outer.card - inner.card) (skewSchur R inner outer) =
      Fintype.card (SkewStandardYoungTableau inner outer) := by
  rw [← hallInner_of_stableHsymm_one_pow_right, hallInner_skewSchur_of_stableHsymm_one_pow]

/-- **The exponential specialization of a skew Schur function**: `ex(s_(λ/μ)) = f^(λ/μ) tᴺ / N!`,
with `N = |λ| - |μ|` and `f^(λ/μ)` the number of standard tableaux of shape `λ/μ`. Both sides
vanish unless `μ ≤ λ`. -/
@[simp]
theorem exponentialSpecialization_skewSchur {R : Type*} [CommRing R] [Algebra ℚ R]
    (inner outer : YoungDiagram) :
    exponentialSpecialization R (skewSchur R inner outer) =
      ((Fintype.card (SkewStandardYoungTableau inner outer) : ℚ) /
        (outer.card - inner.card).factorial) • PowerSeries.X ^ (outer.card - inner.card) := by
  have h : of _ (outer.card - inner.card) (skewSchur R inner outer (outer.card - inner.card)) =
      skewSchur R inner outer := by
    rw [skewSchur_def, of_skew_of_of_apply]
  rw [← h]
  exact exponentialSpecialization_of_eq_natCast_div_smul (by rw [h, squarefreeCoeff_skewSchur])

end YoungDiagram

namespace TauCeti

/-- **The exponential specialization of the skew Jacobi--Trudi determinant**: `ex(s_(λ/μ))` is
`t^(|λ| - |μ|)` times the determinant of the coefficients `1 / (λᵢ - μⱼ - i + j)!`. -/
private theorem exponentialSpecialization_skewSchur_eq_X_pow_mul_C_det {inner outer : YoungDiagram}
    {l : ℕ} (hinner : inner.colLen 0 ≤ l) (houter : outer.colLen 0 ≤ l) :
    exponentialSpecialization ℚ (skewSchur ℚ inner outer) =
      PowerSeries.X ^ (outer.card - inner.card) * PowerSeries.C
        (Matrix.of fun i j : Fin l =>
          if inner.rowLen j + i ≤ outer.rowLen i + j then
            ((outer.rowLen i + j - (inner.rowLen j + i)).factorial : ℚ)⁻¹
          else 0).det := by
  -- The integer degrees of the Jacobi--Trudi entries, in terms of natural numbers.
  have hle (i j : Fin l) : 0 ≤ (outer.rowLen i : ℤ) - inner.rowLen j - (i : ℕ) + (j : ℕ) ↔
      inner.rowLen j + i ≤ outer.rowLen i + j := by omega
  have hnat (i j : Fin l) : ((outer.rowLen i : ℤ) - inner.rowLen j - (i : ℕ) + (j : ℕ)).toNat =
      outer.rowLen i + j - (inner.rowLen j + i) := by omega
  rw [skewSchur_eq_det_hsymmInt hinner houter, AlgHom.map_det, RingHom.map_det,
    ← Matrix.det_pow_toNat_mul_rowLen _ hinner houter]
  · refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Int.exponentialSpecialization_hsymmInt, hle, hnat]
    split_ifs
    · rw [PowerSeries.smul_eq_C_mul, mul_comm]
    · rw [map_zero, mul_zero]
  · intro i j hij
    simp [← hle, not_le.mpr hij]

/-- **Aitken's formula**: for Young diagrams `μ` and `λ` with at most `l` rows and
`N = |λ| - |μ|`, the number of standard tableaux of skew shape `λ/μ` is
`N! det (1 / (λᵢ - μⱼ - i + j)!)_(0 ≤ i, j < l)`, where `λᵢ`, `μⱼ` are the row lengths and the entry
is `0` when `λᵢ - μⱼ - i + j < 0`. For `μ ≤ λ` the bound on the rows of `μ` follows from the one for
`λ`; when `μ ≤ λ` fails both sides vanish. The bound on the rows of `μ` is needed: for `l = 0`,
`μ = (1)` and `λ = ∅` the right side is `1` and there is no tableau. -/
theorem SkewStandardYoungTableau.card_eq_factorial_mul_det {inner outer : YoungDiagram} {l : ℕ}
    (hinner : inner.colLen 0 ≤ l) (houter : outer.colLen 0 ≤ l) :
    (Fintype.card (SkewStandardYoungTableau inner outer) : ℚ) =
      (outer.card - inner.card).factorial *
        (Matrix.of fun i j : Fin l =>
          if inner.rowLen j + i ≤ outer.rowLen i + j then
            ((outer.rowLen i + j - (inner.rowLen j + i)).factorial : ℚ)⁻¹
          else 0).det := by
  -- Compare the coefficients of `t ^ (|λ| - |μ|)` in the two values of `ex(s_(λ/μ))`.
  have h := congrArg (PowerSeries.coeff (outer.card - inner.card))
    (exponentialSpecialization_skewSchur_eq_X_pow_mul_C_det hinner houter)
  simp only [YoungDiagram.exponentialSpecialization_skewSchur, PowerSeries.coeff_smul,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow_self, smul_eq_mul, mul_one, one_mul] at h
  rw [← h, mul_div_cancel₀ _ (by positivity)]

/-- **Standard skew tableaux counted by Littlewood–Richardson coefficients**: the number of standard
tableaux of shape `λ/μ` is `∑_ν c^λ_(μν) f^ν`, the sum running over the partitions `ν` of
`|λ| - |μ|`, where `c^λ_(μν) = Nat.card (LRTableau μ λ ν)` is the Littlewood–Richardson coefficient
and `f^ν` the number of standard Young tableaux of shape `ν`. Both sides vanish unless `μ ≤ λ`. -/
theorem SkewStandardYoungTableau.card_eq_sum_natCard_lrTableau_mul_standardCount
    (inner outer : YoungDiagram) :
    Fintype.card (SkewStandardYoungTableau inner outer) =
      ∑ ν : (outer.card - inner.card).Partition,
        Nat.card (LRTableau inner outer (YoungDiagram.ofPartition ν)) *
          standardCount (YoungDiagram.ofPartition ν) := by
  -- Pair the Littlewood–Richardson expansion `s_(λ/μ) = ∑_ν c^λ_(μν) s_ν` with `h_1ⁿ`.
  have h := hallInner_skewSchur_of_stableHsymm_one_pow (R := ℤ) inner outer
  obtain hlt | hle := lt_or_ge outer.card inner.card
  · rw [skewSchur_eq_zero_of_card_lt hlt, map_zero, LinearMap.zero_apply] at h
    rw [Nat.cast_eq_zero.mp h.symm, eq_comm]
    refine Finset.sum_eq_zero fun ν _ => ?_
    have := isEmpty_lrTableau_of_card_ne (inner := inner) (outer := outer)
      (μ := YoungDiagram.ofPartition ν) (by rw [YoungDiagram.card_ofPartition]; omega)
    rw [Nat.card_of_isEmpty, zero_mul]
  have hν (ν : (outer.card - inner.card).Partition) :
      SymmetricFunction.hallInner ℤ (of _ (outer.card - inner.card) (stableSchur ℤ ν))
          (of _ 1 (stableHsymm ℤ 1) ^ (outer.card - inner.card)) =
        standardCount (YoungDiagram.ofPartition ν) := by
    have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
    have h' := hallInner_skewSchur_of_stableHsymm_one_pow (R := ℤ) ⊥ (YoungDiagram.ofPartition ν)
    rwa [skewSchur_bot, of_stableSchur_shapePartition_ofPartition, YoungDiagram.card_ofPartition,
      hbot, Nat.sub_zero, Fintype.card_congr (SkewStandardYoungTableau.botEquiv _),
      ← standardCount_def] at h'
  rw [skewSchur_eq_sum_natCard_lrTableau (Nat.sub_add_cancel hle), map_sum, LinearMap.sum_apply]
    at h
  simp only [map_nsmul, LinearMap.smul_apply, hν] at h
  rw [← Nat.cast_inj (R := ℤ), ← h]
  push_cast
  simp only [nsmul_eq_mul]

end TauCeti
