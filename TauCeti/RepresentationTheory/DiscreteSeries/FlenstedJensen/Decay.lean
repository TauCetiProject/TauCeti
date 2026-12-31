/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.CompactPart
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NoncompactPart
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Polar
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.PrincipalMinor
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Splitting

/-!
# Decay of Flensted-Jensen's function

Let `l` be an integer parameter with distinct entries of one parity and `g` a signed unitary
matrix. If the entries of `paramAddRho l` at indices of different signs are at least `h` apart,
then the fourth power of the norm of Flensted-Jensen's function at `g` is at most
`(1 + ‖y‖²)⁻ʰ`, where `y` is the noncompact part of `g` and the norm is the Frobenius norm.
One application is to bound integrals of the coefficient away from the maximal compact subgroup.

This follows from a bound in terms of the block diagonal part `a_g = Matrix.compactPart ε g`:
the square of the norm of the function at `g` is at most `|det a_g|⁻ʰ`. For a polar factorization
`g = k z`, the denominator of Flensted-Jensen's integral is at least `|det a_g| ^ (h / 2)` in norm
(`Matrix.PosDef.norm_det_compactPart_pow_le_of_mem_unitaryGroup`).

Together with `(‖g‖ / 2)² ≤ |det a_g|` in the `L²` operator norm
(`Matrix.sq_le_norm_det_compactPart`), the same bound shows that the norm of the function at `g` is
at most `2ʰ ‖g‖⁻ʰ` for a nonempty index type, and gives the corresponding decay of the
discrete-series kernel.

## Main results

* `TauCeti.DiscreteSeries.norm_flenstedJensen_sq_mul_norm_det_compactPart_pow_le_one_of_shifted_gap`
  and `TauCeti.DiscreteSeries.norm_flenstedJensen_sq_mul_norm_det_compactPart_pow_le_one_of_hasGap`:
  determinant decay, for a separated shifted parameter and for a doubled parameter with a gap.
* `TauCeti.DiscreteSeries.norm_flenstedJensen_le_one`: the function is bounded by `1` for distinct
  entries of one parity.
* `TauCeti.DiscreteSeries.norm_flenstedJensen_pow_four_le_of_shifted_gap`: noncompact decay
  controlled by the separation of the shifted parameter at indices of different signs.
* `TauCeti.DiscreteSeries.norm_flenstedJensen_pow_four_le_of_hasGap`: noncompact decay for a
  doubled parameter with `HasGap h`.
* `TauCeti.DiscreteSeries.norm_flenstedJensen_mul_norm_pow_le_of_shifted_gap`,
  `TauCeti.DiscreteSeries.norm_flenstedJensen_mul_norm_pow_le`:
  `‖c_λ(g)‖ * ‖g‖ ^ c ≤ 2 ^ c` in the operator norm, for entries of `λ + ρ` of different signs at
  least `c` apart, and for a parameter of gap `h ≥ c`.
* `TauCeti.DiscreteSeries.norm_flenstedJensen_le_pow`: `‖c_λ(g)‖ ≤ (2 / ‖g‖) ^ c` for nonempty `ι`
  and `c ≤ h`.
* `TauCeti.DiscreteSeries.norm_flenstedJensenKernel_mul_norm_pow_le`:
  `‖e_λ(g)‖ * ‖g‖ ^ c ≤ formalDegree ε l * 2 ^ c` for the discrete-series kernel `e_λ` and `c ≤ h`.

## References

* `New.DiscreteSeries.norm_dsCoeff_pow_four_le` in `src/New/Appendix/DiscreteSeries/`
  (`Localization.lean`) of <https://github.com/leanprover-community/riemann-hypothesis>
  at `bc0e48a9c6` (Apache 2.0), descended from <https://github.com/lsernau/grh-lean>.
* The determinant decay and the operator-norm decay are adapted from
  `New.norm_dsCoeff_sq_mul_det_pow_le_one` and `New.DiscreteSeries.norm_dsCoeff_le_pow` in
  `src/Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability.lean` of the same repository.
-/

public section

open Matrix TauCeti.Fock
open scoped ComplexOrder

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {l : ι → ℤ}

/-- **Determinant decay of Flensted-Jensen's function.** Let `l` have distinct entries of one
parity, and let `g` preserve the Hermitian form with signs `ε`. If the entries of `paramAddRho l`
at indices of different signs are at least `h` apart, then `‖c_λ(g)‖ ^ 2 * ‖a_g.det‖ ^ h ≤ 1`,
where `a_g` is the compact part of `g`. -/
theorem norm_flenstedJensen_sq_mul_norm_det_compactPart_pow_le_one_of_shifted_gap {h : ℕ}
    (hl : l.Injective) (hpar : ∀ i j, Even (l i - l j))
    (hgap : ∀ i j, ε i ≠ ε j → (h : ℤ) ≤ |paramAddRho l i - paramAddRho l j|)
    (g : TauCeti.Fock.unitaryGroup ε) :
    ‖flenstedJensen ε l g.val.val‖ ^ 2 * ‖(compactPart ε g.val.val).det‖ ^ h ≤ 1 := by
  obtain ⟨k, hk, hku, z, hz, hz_pos, hg⟩ :=
    Matrix.unitaryGroupOf.exists_unitary_mul_posDef_eq signMatrix_mul_signMatrix g.property
  have hk_mem : k ∈ maxCompact ε :=
    (mem_maxCompact_iff ε).2 ⟨hk, mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 hku⟩
  have hk_diag := (mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε hk).1 hk_mem
  have hkz : k.val⁻¹ * g.val.val = z.val := by
    rw [hg, Units.val_mul, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 k.det_ne_zero)]
  rw [flenstedJensen_eq_flenstedJensenIntegral hl hpar
    (isStrictlyAccretive_inv_compactPart_mul_coe g) hk_diag
    (hkz.symm ▸ hz_pos.isStrictlyAccretive), hkz]
  have hz_form : z.valᴴ * diagonal (fun i ↦ ((ε i : ℤ) : ℂ)) * z.val =
      diagonal (fun i ↦ ((ε i : ℤ) : ℂ)) := by
    simpa only [signMatrix_eq_diagonal, star_eq_conjTranspose] using mem_unitaryGroupOf_iff.1 hz
  let D := ‖(compactPart ε z.val).det‖
  have hD : 0 < D := norm_pos_iff.2 (det_compactPart_ne_zero hz_form)
  have hDh : 0 < D ^ h := pow_pos hD _
  have hden (u : maxCompact ε) :
      √(D ^ h) ≤ ‖(star u.val.val * z.val * u.val.val).principalMinorProd (-paramAddRho l)‖ := by
    have hu := mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 ((mem_maxCompact_iff ε).1 u.property).2
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Real.sq_sqrt hDh.le, star_eq_conjTranspose]
    refine hz_pos.norm_det_compactPart_pow_le_of_mem_unitaryGroup hz_form
      (fun i j hij ↦ ?_) hu (compactPart_coe_maxCompact u)
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hgap i j hij
  have hbound := norm_flenstedJensenIntegral_le_inv (l := l) ⟨k, hk_mem⟩ z.val
    (Real.sqrt_pos.2 hDh) hden
  have hdet : ‖(compactPart ε g.val.val).det‖ = D := by
    rw [hg, Units.val_mul,
      compactPart_mul_of_compactPart_eq_left (compactPart_eq_self_of_mem_maxCompact hk_mem),
      det_mul, norm_mul, CStarRing.norm_of_mem_unitary (det_of_mem_unitary hku), one_mul]
  rw [hdet, ← le_div_iff₀ hDh, one_div, ← Real.sq_sqrt hDh.le, ← inv_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hbound 2

/-- For a doubled parameter `l = 2λ` of gap `h`, a natural number `c ≤ h` and `g ∈ U(ε)`,
`‖c_λ(g)‖ ^ 2 * ‖a_g.det‖ ^ c ≤ 1`, where `a_g` is the compact part of `g`. -/
theorem norm_flenstedJensen_sq_mul_norm_det_compactPart_pow_le_one_of_hasGap {h c : ℕ}
    (hl : HasGap h ε l) (hc : c ≤ h) (g : TauCeti.Fock.unitaryGroup ε) :
    ‖flenstedJensen ε l g.val.val‖ ^ 2 * ‖(compactPart ε g.val.val).det‖ ^ c ≤ 1 :=
  norm_flenstedJensen_sq_mul_norm_det_compactPart_pow_le_one_of_shifted_gap hl.injective
    (fun i j ↦ by simpa using (hl.parity i).sub (hl.parity j))
    (fun _ _ hij ↦ (hl.mono hc).le_abs_paramAddRho_sub hij) g

/-- For an injective `l` whose entries all have the same parity, `‖c_λ(g)‖ ≤ 1` for every
`g ∈ U(ε)`. -/
theorem norm_flenstedJensen_le_one (hl : l.Injective) (hpar : ∀ i j, Even (l i - l j))
    (g : TauCeti.Fock.unitaryGroup ε) : ‖flenstedJensen ε l g.val.val‖ ≤ 1 := by
  have h := norm_flenstedJensen_sq_mul_norm_det_compactPart_pow_le_one_of_shifted_gap
    (h := 0) hl hpar (fun _ _ _ ↦ abs_nonneg _) g
  rwa [pow_zero, mul_one, sq_le_one_iff₀ (norm_nonneg _)] at h

/-! ### Decay in the noncompact part -/

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- Let `l` have distinct entries of one parity, and let `g` preserve the Hermitian form with
signs `ε`. If the entries of `paramAddRho l` at indices of different signs are at least `h` apart,
then the fourth power of the norm of the Flensted-Jensen coefficient is at most
`((1 + ‖y‖ ^ 2) ^ h)⁻¹`, where `y` is the noncompact part of `g` with its Frobenius norm. -/
theorem norm_flenstedJensen_pow_four_le_of_shifted_gap {h : ℕ} (hl : l.Injective)
    (hpar : ∀ i j, Even (l i - l j))
    (hgap : ∀ i j, ε i ≠ ε j → (h : ℤ) ≤ |paramAddRho l i - paramAddRho l j|)
    (g : TauCeti.Fock.unitaryGroup ε) :
    ‖flenstedJensen ε l g.val.val‖ ^ 4 ≤ ((1 + ‖noncompactPart ε g.val.val‖ ^ 2) ^ h)⁻¹ := by
  have hform : g.val.valᴴ * diagonal (fun i ↦ ((ε i : ℤ) : ℂ)) * g.val.val =
      diagonal (fun i ↦ ((ε i : ℤ) : ℂ)) := by
    simpa only [signMatrix_eq_diagonal, star_eq_conjTranspose] using
      mem_unitaryGroupOf_iff.1 g.property
  let D := ‖(compactPart ε g.val.val).det‖
  have hD : 0 < D := norm_pos_iff.2 (det_compactPart_ne_zero hform)
  have hdecay : ‖flenstedJensen ε l g.val.val‖ ^ 2 ≤ (D ^ h)⁻¹ := by
    rw [← one_div, le_div_iff₀ (pow_pos hD h)]
    exact norm_flenstedJensen_sq_mul_norm_det_compactPart_pow_le_one_of_shifted_gap hl hpar hgap g
  calc
    _ = (‖flenstedJensen ε l g.val.val‖ ^ 2) ^ 2 := by rw [← pow_mul]
    _ ≤ ((D ^ h)⁻¹) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hdecay 2
    _ = ((D ^ 2) ^ h)⁻¹ := by rw [inv_pow, pow_right_comm]
    _ ≤ _ := by
      gcongr
      exact one_add_frobenius_norm_noncompactPart_sq_le_norm_det_compactPart_sq hform

/-- If `l` has gap `h` for the signs `ε` and `g` preserves the corresponding Hermitian form,
then the fourth power of the norm of its Flensted-Jensen coefficient is at most
`((1 + ‖y‖ ^ 2) ^ h)⁻¹`, where `y` is the noncompact part of `g` with its Frobenius norm. -/
theorem norm_flenstedJensen_pow_four_le_of_hasGap {h : ℕ} (hl : HasGap h ε l)
    (g : TauCeti.Fock.unitaryGroup ε) :
    ‖flenstedJensen ε l g.val.val‖ ^ 4 ≤ ((1 + ‖noncompactPart ε g.val.val‖ ^ 2) ^ h)⁻¹ :=
  norm_flenstedJensen_pow_four_le_of_shifted_gap hl.injective
    (fun i j ↦ by simpa using (hl.parity i).sub (hl.parity j))
    (fun _ _ hij ↦ hl.le_abs_paramAddRho_sub hij) g

end Frobenius

/-! ### Polynomial decay in the operator norm -/

section L2Operator

open scoped Matrix.Norms.L2Operator

/-- **Weighted decay of Flensted-Jensen's function.** Let `l` have distinct entries of one parity,
with the entries of `paramAddRho l` at indices of different signs at least `c` apart. Then
`‖c_λ(g)‖ * ‖g‖ ^ c ≤ 2 ^ c` in the `L²` operator norm for every `g ∈ U(ε)`. -/
theorem norm_flenstedJensen_mul_norm_pow_le_of_shifted_gap {c : ℕ} (hl : l.Injective)
    (hpar : ∀ i j, Even (l i - l j))
    (hgap : ∀ i j, ε i ≠ ε j → (c : ℤ) ≤ |paramAddRho l i - paramAddRho l j|)
    (g : unitaryGroup ε) :
    ‖flenstedJensen ε l g.val.val‖ * ‖g.val.val‖ ^ c ≤ 2 ^ c := by
  have hform : g.val.valᴴ * diagonal (fun i ↦ (ε i : ℂ)) * g.val.val =
      diagonal (fun i ↦ (ε i : ℂ)) := by
    simpa only [signMatrix_eq_diagonal, star_eq_conjTranspose] using
      mem_unitaryGroupOf_iff.1 g.property
  have hsq : (‖flenstedJensen ε l g.val.val‖ * (‖g.val.val‖ / 2) ^ c) ^ 2 ≤ 1 :=
    calc (‖flenstedJensen ε l g.val.val‖ * (‖g.val.val‖ / 2) ^ c) ^ 2
        = ‖flenstedJensen ε l g.val.val‖ ^ 2 * ((‖g.val.val‖ / 2) ^ 2) ^ c := by
          rw [mul_pow, pow_right_comm]
      _ ≤ ‖flenstedJensen ε l g.val.val‖ ^ 2 * ‖(compactPart ε g.val.val).det‖ ^ c := by
          gcongr
          exact sq_le_norm_det_compactPart ε hform
      _ ≤ 1 :=
          norm_flenstedJensen_sq_mul_norm_det_compactPart_pow_le_one_of_shifted_gap hl hpar hgap g
  have hle := (sq_le_one_iff₀ (by positivity)).1 hsq
  rwa [div_pow, ← mul_div_assoc, div_le_one₀ (by positivity)] at hle

/-- For a parameter `l = 2λ` of gap `h`, a natural number `c ≤ h` and `g ∈ U(ε)`,
`‖c_λ(g)‖ * ‖g‖ ^ c ≤ 2 ^ c` in the `L²` operator norm. -/
theorem norm_flenstedJensen_mul_norm_pow_le {h c : ℕ} (hg : HasGap h ε l) (hc : c ≤ h)
    (g : unitaryGroup ε) :
    ‖flenstedJensen ε l g.val.val‖ * ‖g.val.val‖ ^ c ≤ 2 ^ c :=
  norm_flenstedJensen_mul_norm_pow_le_of_shifted_gap hg.injective
    (fun i j ↦ by simpa using (hg.parity i).sub (hg.parity j))
    (fun _ _ hij ↦ (hg.mono hc).le_abs_paramAddRho_sub hij) g

/-- **Polynomial decay of Flensted-Jensen's function.** For nonempty `ι`, a parameter `l = 2λ`
of gap `h`, a natural number `c ≤ h`, and `g ∈ U(ε)`, `‖c_λ(g)‖ ≤ (2 / ‖g‖) ^ c` in the `L²`
operator norm. -/
theorem norm_flenstedJensen_le_pow [Nonempty ι] {h c : ℕ} (hg : HasGap h ε l)
    (hc : c ≤ h) (g : unitaryGroup ε) :
    ‖flenstedJensen ε l g.val.val‖ ≤ (2 / ‖g.val.val‖) ^ c := by
  have hnorm : 0 < ‖g.val.val‖ := zero_lt_one.trans_le
    (one_le_norm_val_of_mem_unitaryGroupOf Fock.signMatrix_mem_unitary g.property)
  rw [div_pow, le_div_iff₀ (pow_pos hnorm c)]
  exact norm_flenstedJensen_mul_norm_pow_le hg hc g

/-- **Decay of the Flensted-Jensen kernel.** For a parameter `l = 2λ` of gap `h`, a natural number
`c ≤ h`, and `g ∈ U(ε)`, `‖e_λ(g)‖ * ‖g‖ ^ c ≤ formalDegree ε l * 2 ^ c`. -/
theorem norm_flenstedJensenKernel_mul_norm_pow_le {n : ℕ} {ε : Fin n → ℤˣ} {l : Fin n → ℤ}
    [MeasurableSpace (unitaryGroup ε)] {h c : ℕ}
    (hg : HasGap h ε l) (hc : c ≤ h) (g : unitaryGroup ε) :
    ‖flenstedJensenKernel ε l g.val.val‖ * ‖g.val.val‖ ^ c ≤ formalDegree ε l * 2 ^ c := by
  rw [flenstedJensenKernel_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (formalDegree_nonneg ε l), RCLike.norm_conj, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_flenstedJensen_mul_norm_pow_le hg hc g)
    (formalDegree_nonneg ε l)

end L2Operator

end TauCeti.DiscreteSeries
