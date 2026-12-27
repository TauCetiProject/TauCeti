/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.ReducedExponential
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen

import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Splitting

/-!
# Flensted-Jensen's integral at the reduced exponential

Let `l` be a doubled Harish-Chandra parameter for the signature `ε`, and let `ĝ` be the reduced
exponential (`Matrix.reducedExp`) of a small matrix `Z`, taken for the ranking of the indices by
`l`. It is obtained from `exp Z` by multiplying on the left and on the right by unipotent block
diagonal matrices, which are triangular for `l` and for `-l`. Flensted-Jensen's integral transforms
under such factors by characters of their diagonals, which are trivial here, so it has the same
value at `ĝ` and at `exp Z`.

## Main results

* `TauCeti.DiscreteSeries.flenstedJensenIntegral_one_reducedExp`: the equality of the two values.

## References

* P. Nelson, A. Venkatesh, *The orbit method and analysis of automorphic forms*, Acta Math. 226
  (2021), for coherent states and the asymptotics of matrix coefficients near the identity.
* B. Sun, *Matrix coefficients of cohomologically induced representations*, Compositio Math. 143
  (2007), for the integral formula.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0, Copyright 2026 Anthropic, PBC): the statement corresponds to
  `New.DiscreteSeries.flenstedJensen_reducedExp` in
  `src/New/Appendix/DiscreteSeries/OneMinor.lean`.
-/

public section

open scoped Matrix.Norms.Frobenius
open Matrix NormedSpace TauCeti.Fock

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {l : ι → ℤ}

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- Every diagonal character is `1` on the exponential of a strictly block triangular matrix. -/
private theorem diagChar_exp_eq_one {M : Matrix ι ι ℂ} {b : ι → ℤ}
    (hM : M.StrictBlockTriangular b) (w : ι → ℤ) : diagChar w (exp M) = 1 := by
  simp [diagChar_def, hM.normedSpace_exp_apply_of_le le_rfl]

/-- A product of exponentials of three matrices of Frobenius norm at most `1 / 20` is strictly
accretive. -/
private theorem isStrictlyAccretive_exp_mul_exp_mul_exp {A Z B : Matrix ι ι ℂ}
    (hA : ‖A‖ ≤ 1 / 20) (hZ : ‖Z‖ ≤ 1 / 20) (hB : ‖B‖ ≤ 1 / 20) :
    (exp A * exp Z * exp B).IsStrictlyAccretive := by
  have : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ _
  have hexp {X : Matrix ι ι ℂ} (hX : ‖X‖ ≤ 1 / 20) : ‖exp X - 1‖ ≤ 1 / 10 := by
    have h1 : ‖exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := norm_exp_sub_one_le X
    have h2 : Real.exp ‖X‖ ≤ Real.exp (1 / 20) := Real.exp_le_exp.2 hX
    have h3 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 20) (by norm_num) (by norm_num)
    norm_num at h3
    linarith
  have hA' := hexp hA
  have hZ' := hexp hZ
  have hB' := hexp hB
  set a := exp A - 1 with ha
  set z := exp Z - 1 with hz
  set b := exp B - 1 with hb
  refine isStrictlyAccretive_of_frobenius_norm_sub_one_lt ?_
  have hsum : exp A * exp Z * exp B - 1 = a + z + b + a * z + (a + z + a * z) * b := by
    rw [ha, hz, hb]
    noncomm_ring
  have haz : ‖a * z‖ ≤ 1 / 100 := by
    grw [norm_mul_le, hA', hZ']
    norm_num
  have hazb : ‖(a + z + a * z) * b‖ ≤ 1 / 10 := by
    grw [norm_mul_le, norm_add_le, norm_add_le, hA', hZ', haz, hB']
    norm_num
  grw [hsum, norm_add_le, norm_add_le, norm_add_le, norm_add_le, hA', hZ', hB', haz, hazb]
  norm_num

/-- **Flensted-Jensen's integral at the reduced exponential.** Let the entries of the doubled
parameter `l` be distinct and of one parity, and let `Z` be a complex matrix of Frobenius norm at
most `1 / 20`. Then the integral of `l` with splitting matrix `1`
(`TauCeti.DiscreteSeries.flenstedJensenIntegral`) has the same value at the reduced exponential of
`Z` for the signature `ε` and the ranking `l` as at `exp Z`. -/
theorem flenstedJensenIntegral_one_reducedExp (hl : l.Injective) (hpar : ∀ a b, Even (l a - l b))
    {Z : Matrix ι ι ℂ} (hZ : ‖Z‖ ≤ 1 / 20) :
    flenstedJensenIntegral ε l 1 (Z.reducedExp ε l) = flenstedJensenIntegral ε l 1 (exp Z) := by
  rw [reducedExp_def]
  set A := -Z.blockStrictUpperPart ε l with hA
  set B := -Z.blockStrictUpperPart ε (OrderDual.toDual ∘ l) with hB
  -- The two factors are block diagonal and strictly triangular for `l` and for `-l`.
  have hAε : A ∈ blockDiagonalSubalgebra ε :=
    (mem_blockDiagonalSubalgebra_iff_apply_eq_zero).2 fun i j hij ↦ by simp [hA, hij]
  have hBε : B ∈ blockDiagonalSubalgebra ε :=
    (mem_blockDiagonalSubalgebra_iff_apply_eq_zero).2 fun i j hij ↦ by simp [hB, hij]
  have hAl : A.StrictBlockTriangular l := fun i j hij ↦ by simp [hA, hij.not_gt]
  have hBl : B.StrictBlockTriangular (-l) := fun i j hij ↦ by
    simp [hB, (neg_le_neg_iff.1 hij).not_gt]
  -- They are entrywise dominated by `Z`.
  have hA20 : ‖A‖ ≤ 1 / 20 := (frobenius_norm_le_of_norm_le fun i j ↦ by
    simp only [hA, Matrix.neg_apply, norm_neg, blockStrictUpperPart_apply]
    split_ifs <;> simp).trans hZ
  have hB20 : ‖B‖ ≤ 1 / 20 := (frobenius_norm_le_of_norm_le fun i j ↦ by
    simp only [hB, Matrix.neg_apply, norm_neg, blockStrictUpperPart_apply]
    split_ifs <;> simp).trans hZ
  have hexpε {M : Matrix ι ι ℂ} (hM : M ∈ blockDiagonalSubalgebra ε) :
      exp M ∈ blockDiagonalSubalgebra ε :=
    mem_blockDiagonalSubalgebra.2 (mem_blockDiagonalSubalgebra.1 hM).exp_left
  have hZacc : (exp Z).IsStrictlyAccretive := by
    simpa using isStrictlyAccretive_exp_mul_exp_mul_exp (A := 0) (B := 0) (by simp) hZ (by simp)
  rw [flenstedJensenIntegral_one_mul_mul hl hpar (hexpε hAε)
    (BlockTriangular.exp fun i j hij ↦ hAl hij.le) (hexpε hBε)
    (BlockTriangular.exp fun i j hij ↦ hBl hij.le) hZacc
    (isStrictlyAccretive_exp_mul_exp_mul_exp hA20 hZ hB20), diagChar_exp_eq_one hAl,
    diagChar_exp_eq_one hBl, one_mul, one_mul]

end TauCeti.DiscreteSeries
