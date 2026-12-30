/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.RepresentationTheory.DiscreteSeries.DoubledParameter
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.CompactPart
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Polar
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.PrincipalMinor
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Analytic
import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Splitting
import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic

/-!
# Polynomial decay, square integrability and formal degree of Flensted-Jensen's function

Let `ε : ι → ℤˣ` be signs, `U(ε) = TauCeti.Fock.unitaryGroup ε` the unitary group of `diag(ε)`,
and `l = 2λ` a doubled Harish-Chandra parameter of gap `h` (`TauCeti.DiscreteSeries.HasGap h ε l`).
For `g ∈ U(ε)` with polar factorization `g = k z` (`k ∈ K_ε`, `z` positive definite),
`c_λ(g) = Ξ_l(k, z)` (`TauCeti.DiscreteSeries.flenstedJensen_eq_flenstedJensenIntegral`). Bounding
the denominator of `Ξ_l(k, z)` from below by `|det a_g| ^ (c / 2)`
(`Matrix.PosDef.norm_det_compactPart_pow_le_of_mem_unitaryGroup`) and the numerator by Cauchy's
inequality gives `|c_λ(g)|² · |det a_g|^c ≤ 1` for every `c ≤ h`, where
`a_g = Matrix.compactPart ε g`. Combined with `(‖g‖ / 2)² ≤ |det a_g|`
(`Matrix.sq_le_norm_det_compactPart`), this yields the polynomial decay
`|c_λ(g)| ≤ (2 / ‖g‖)^c` in the `L²` operator norm.

For a left-invariant measure `μ` on `U(ε)` finite on compact sets (such as the compact-dual
measure `Matrix.unitaryGroupOf.compactDualMeasure (Fock.signMatrix ε)`), the norm-ball covering
bound (`Matrix.unitaryGroupOf.integrable_norm_rpow_neg`) then shows that `c_λ` is square
integrable as soon as `2 |ι|² < h` (making the formal degree `deg_λ` strictly positive), and that
`g ↦ c_λ(g) ‖g‖^C` and `g ↦ ‖e_λ(g)‖ ‖g‖^C` are integrable as soon as `4 |ι|² + C < h`. In
particular, for a parameter of large gap `500 |ι|³ + A`
(`TauCeti.DiscreteSeries.HasLargeGap A ε l`), this supplies the decay and moment conditions of
`TauCeti.CMType.isCuspKernel_prod_unitaryAt` for the discrete-series kernel
`e_λ = deg_λ · conj c_λ`.

## Main results

* `TauCeti.DiscreteSeries.norm_flenstedJensen_sq_mul_det_compactPart_pow_le_one`:
  `‖c_λ(g)‖ ^ 2 * ‖(compactPart ε g).det‖ ^ c ≤ 1` for `c ≤ h`.
* `TauCeti.DiscreteSeries.norm_flenstedJensen_le_one`: `‖c_λ(g)‖ ≤ 1` for injective `l` with
  entries of one parity.
* `TauCeti.DiscreteSeries.norm_flenstedJensen_le_pow`: `‖c_λ(g)‖ ≤ (2 / ‖g‖) ^ c` for `c ≤ h`.
* `TauCeti.DiscreteSeries.integrable_flenstedJensen_mul_norm_pow`: `g ↦ c_λ(g) * ‖g‖ ^ C` is
  integrable for `4 |ι|² + C < h`.
* `TauCeti.DiscreteSeries.memLp_flenstedJensen`: `c_λ ∈ L²(U(ε), μ)` for `2 |ι|² < h`.
* `TauCeti.DiscreteSeries.formalDegree_pos`, `TauCeti.DiscreteSeries.HasLargeGap.formalDegree_pos`:
  `0 < formalDegree ε l`.
* `TauCeti.DiscreteSeries.norm_flenstedJensenKernel_mul_norm_pow_le`:
  `‖e_λ(g)‖ * ‖g‖ ^ c ≤ formalDegree ε l * 2 ^ c` for `c ≤ h`.
* `TauCeti.DiscreteSeries.integrable_norm_flenstedJensenKernel_mul_norm_pow`,
  `TauCeti.DiscreteSeries.HasLargeGap.integrable_norm_flenstedJensenKernel_mul_norm_pow`:
  `g ↦ ‖e_λ(g)‖ * ‖g‖ ^ C` is integrable for `compactDualMeasure`.

## Provenance

Adapted from `New.norm_dsCoeff_sq_mul_det_pow_le_one`, `New.DiscreteSeries.norm_dsCoeff_le_pow`,
`New.HCParam.HasLargeGap.integrable_mul_norm_pow`, `New.HCParam.HasLargeGap.memLp`,
`New.formalDegree_pos` and `New.HCParam.HasLargeGap.integrable_dsKernel_mul_norm_pow` in
`src/Lib/DiscreteSeries/FlenstedJensen/SquareIntegrability.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0,
descended from <https://github.com/lsernau/grh-lean>, Copyright 2026 Anthropic, PBC). The
integrability statements are given at the sharper `HasGap` threshold (`2 |ι|² < h` for `L²` and
`4 |ι|² + C < h` for the `C`-th moment) and for any left-invariant measure finite on compact sets.
-/

public section

noncomputable section

open Matrix MeasureTheory TauCeti.Fock
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-! ### Decay of Flensted-Jensen's function -/

private theorem compactPart_eq_self_of_mem_maxCompact {k : GL ι ℂ} (hk : k ∈ maxCompact ε) :
    compactPart ε (k : Matrix ι ι ℂ) = (k : Matrix ι ι ℂ) :=
  Matrix.compactPart_eq_self_iff_mem_blockDiagonalSubalgebra.2
    ((mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε (maxCompact_le_unitaryGroup ε hk)).1 hk)

/-- Integral bound for `Ξ_l(k, z)` given a uniform lower bound `√D` on the denominator. -/
private theorem norm_flenstedJensenIntegral_le_inv_sqrt (l : ι → ℤ) (km : maxCompact ε)
    (z : Matrix ι ι ℂ) {D : ℝ} (hD_pos : 0 < D)
    (h_denom : ∀ u : maxCompact ε,
      √D ≤ ‖(star ((u : GL ι ℂ) : Matrix ι ι ℂ) * z *
        ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l)‖) :
    ‖flenstedJensenIntegral ε l ((km : GL ι ℂ) : Matrix ι ι ℂ) z‖ ≤ 1 / √D := by
  let f (u : maxCompact ε) : ℝ :=
    ‖((u : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)‖ ^ 2
  have hf_int : Integrable f (haarProb (maxCompact ε)) :=
    integrable_norm_principalMinorProd_sq_maxCompact ε (lowestKType ε l)
  have h_point (u : maxCompact ε) :
      ‖(((km : GL ι ℂ) : Matrix ι ι ℂ) * ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd
            (lowestKType ε l) *
          conj (((u : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)) /
          (star ((u : GL ι ℂ) : Matrix ι ι ℂ) * z *
            ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd (-paramAddRho l)‖ ≤
        (f (km * u) + f u) / 2 / √D := by
    rw [norm_div, norm_mul, RCLike.norm_conj]
    have hnum : ‖(((km : GL ι ℂ) : Matrix ι ι ℂ) * ((u : GL ι ℂ) : Matrix ι ι ℂ)).principalMinorProd
          (lowestKType ε l)‖ *
        ‖((u : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)‖ ≤
        (f (km * u) + f u) / 2 := by
      have h2 := two_mul_le_add_sq
        ‖(((km * u : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)‖
        ‖((u : GL ι ℂ) : Matrix ι ι ℂ).principalMinorProd (lowestKType ε l)‖
      have hmul : (((km * u : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ) =
          ((km : GL ι ℂ) : Matrix ι ι ℂ) * ((u : GL ι ℂ) : Matrix ι ι ℂ) := by
        simp [Subgroup.coe_mul, Units.val_mul]
      dsimp only [f]
      rw [hmul] at h2 ⊢
      linarith
    exact (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hD_pos) (h_denom u))
  rw [flenstedJensenIntegral_def, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (kTypeNormSq_nonneg ε _)]
  have hint_le := norm_integral_le_of_norm_le
    (((hf_int.comp_mul_left km).add hf_int).div_const 2 |>.div_const √D)
    (.of_forall h_point)
  have hint_eq : ∫ u : maxCompact ε, (f (km * u) + f u) / 2 / √D ∂haarProb (maxCompact ε) =
      kTypeNormSq ε (lowestKType ε l) / √D := by
    rw [integral_div, integral_div, integral_add (hf_int.comp_mul_left km) hf_int,
      MeasureTheory.integral_mul_left_eq_self f km, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero,
      ← kTypeNormSq_def]
  simp only [Pi.add_apply] at hint_le
  rw [hint_eq] at hint_le
  rw [div_le_div_iff₀ (kTypeNormSq_pos ε _) (Real.sqrt_pos.2 hD_pos)]
  linarith [(le_div_iff₀ (Real.sqrt_pos.2 hD_pos)).1 hint_le]

/-- Shared polar-factorization proof of the determinant decay bound under a cross-sign separation
on `paramAddRho l`. -/
private theorem norm_flenstedJensen_sq_mul_det_compactPart_pow_le_one_of_gap {c : ℕ} {l : ι → ℤ}
    (hl : l.Injective) (hpar : ∀ a b, Even (l a - l b))
    (hgap : ∀ a b, ε a ≠ ε b → (c : ℤ) ≤ |(-paramAddRho l) a - (-paramAddRho l) b|)
    (g : unitaryGroup ε) :
    ‖flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ 2 *
      ‖(compactPart ε ((g : GL ι ℂ) : Matrix ι ι ℂ)).det‖ ^ c ≤ 1 := by
  have hJ_sq : signMatrix ε * signMatrix ε = 1 := by
    rw [signMatrix_eq_diagonal]; exact TauCeti.diagonal_intCast_units_mul_self ε
  obtain ⟨k, hk_mem, hk_u, z, hz_mem, hz_pos, hgkz⟩ :=
    unitaryGroupOf.exists_unitary_mul_posDef_eq hJ_sq g.property
  have hk_max : k ∈ maxCompact ε :=
    (mem_maxCompact_iff ε).2 ⟨hk_mem, mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 hk_u⟩
  have hk_bd : (k : Matrix ι ι ℂ) ∈ blockDiagonalSubalgebra ε :=
    (mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε hk_mem).1 hk_max
  have hgkzM : ((g : GL ι ℂ) : Matrix ι ι ℂ) = (k : Matrix ι ι ℂ) * (z : Matrix ι ι ℂ) := by
    simpa [Units.val_mul] using congrArg (fun u : GL ι ℂ ↦ (u : Matrix ι ι ℂ)) hgkz
  have hkg : (k : Matrix ι ι ℂ)⁻¹ * ((g : GL ι ℂ) : Matrix ι ι ℂ) = (z : Matrix ι ι ℂ) := by
    rw [hgkzM, ← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.1 k.isUnit),
      Matrix.one_mul]
  have h_eq : flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ) =
      flenstedJensenIntegral ε l (k : Matrix ι ι ℂ) (z : Matrix ι ι ℂ) := by
    rw [flenstedJensen_eq_flenstedJensenIntegral hl hpar
      (isStrictlyAccretive_inv_compactPart_mul_coe g) hk_bd (hkg.symm ▸ hz_pos.isStrictlyAccretive),
      hkg]
  set D : ℝ := ‖(compactPart ε ((g : GL ι ℂ) : Matrix ι ι ℂ)).det‖ ^ c with hD
  have hD_eq : D = ‖(compactPart ε (z : Matrix ι ι ℂ)).det‖ ^ c := by
    rw [hD, hgkzM,
      compactPart_mul_of_compactPart_eq_left (compactPart_eq_self_of_mem_maxCompact hk_max),
      det_mul, norm_mul, CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hk_u), one_mul]
  have hD_pos : 0 < D := by
    rw [hD_eq]
    exact pow_pos (norm_pos_iff.2 (hz_pos.posDef_compactPart ε).det_pos.ne') c
  have hz_form : (z : Matrix ι ι ℂ)ᴴ * diagonal (fun i ↦ (ε i : ℂ)) * (z : Matrix ι ι ℂ) =
      diagonal (fun i ↦ (ε i : ℂ)) := by
    simpa [signMatrix_eq_diagonal, star_eq_conjTranspose] using mem_unitaryGroupOf_iff.1 hz_mem
  have h_psi : ‖flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ≤ 1 / √D := by
    rw [h_eq]
    refine norm_flenstedJensenIntegral_le_inv_sqrt l ⟨k, hk_max⟩ (z : Matrix ι ι ℂ) hD_pos
      fun u ↦ ?_
    have hu_u : ((u : GL ι ℂ) : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ :=
      mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 ((mem_maxCompact_iff ε).1 u.property).2
    rw [Real.sqrt_le_iff]
    exact ⟨norm_nonneg _, hD_eq.trans_le
      (hz_pos.norm_det_compactPart_pow_le_of_mem_unitaryGroup hz_form hgap hu_u
        (compactPart_eq_self_of_mem_maxCompact u.property))⟩
  calc ‖flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ 2 * D
      ≤ (1 / √D) ^ 2 * D := by gcongr
    _ = 1 := by rw [div_pow, one_pow, Real.sq_sqrt hD_pos.le, one_div_mul_cancel hD_pos.ne']

/-- **Determinant decay of Flensted-Jensen's function.** For a parameter `l = 2λ` of gap `h`,
a natural number `c ≤ h`, and `g ∈ U(ε)`,
`‖c_λ(g)‖ ^ 2 * ‖(compactPart ε g).det‖ ^ c ≤ 1`. -/
theorem norm_flenstedJensen_sq_mul_det_compactPart_pow_le_one {h c : ℕ} {l : ι → ℤ}
    (hg : HasGap h ε l) (hc : c ≤ h) (g : unitaryGroup ε) :
    ‖flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ 2 *
      ‖(compactPart ε ((g : GL ι ℂ) : Matrix ι ι ℂ)).det‖ ^ c ≤ 1 :=
  norm_flenstedJensen_sq_mul_det_compactPart_pow_le_one_of_gap hg.injective
    (fun a b ↦ by
      have ha := hg.parity a; have hb := hg.parity b
      have : l a - l b = (l a + Fintype.card ι - 1) - (l b + Fintype.card ι - 1) := by omega
      rw [this]; exact ha.sub hb)
    (fun a b hab ↦ by
      simp only [Pi.neg_apply, neg_sub_neg, abs_sub_comm]
      exact (Int.ofNat_le.2 hc).trans (hg.le_abs_paramAddRho_sub hab))
    g

/-- For an injective `l` whose entries all have the same parity, `‖c_λ(g)‖ ≤ 1` for every
`g ∈ U(ε)`. -/
theorem norm_flenstedJensen_le_one {l : ι → ℤ} (hl : l.Injective)
    (hpar : ∀ a b, Even (l a - l b)) (g : unitaryGroup ε) :
    ‖flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ≤ 1 := by
  have h0 := norm_flenstedJensen_sq_mul_det_compactPart_pow_le_one_of_gap (c := 0) hl hpar
    (fun _ _ _ ↦ abs_nonneg _) g
  rw [pow_zero, mul_one] at h0
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h0

/-- **Polynomial decay of Flensted-Jensen's function.** For nonempty `ι`, a parameter `l = 2λ`
of gap `h`, `c ≤ h`, and `g ∈ U(ε)`, `‖c_λ(g)‖ ≤ (2 / ‖g‖) ^ c` in the `L²` operator norm. -/
theorem norm_flenstedJensen_le_pow [Nonempty ι] {h c : ℕ} {l : ι → ℤ} (hg : HasGap h ε l)
    (hc : c ≤ h) (g : unitaryGroup ε) :
    ‖flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ≤
      (2 / ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖) ^ c := by
  have hg_form : ((g : GL ι ℂ) : Matrix ι ι ℂ)ᴴ * diagonal (fun i ↦ (ε i : ℂ)) *
      ((g : GL ι ℂ) : Matrix ι ι ℂ) = diagonal (fun i ↦ (ε i : ℂ)) := by
    simpa [signMatrix_eq_diagonal, star_eq_conjTranspose] using mem_unitaryGroupOf_iff.1 g.property
  have hnorm_pos : 0 < ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ :=
    zero_lt_one.trans_le
      (one_le_norm_val_of_mem_unitaryGroupOf Fock.signMatrix_mem_unitary g.property)
  have hsq : (‖flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ *
      (‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ / 2) ^ c) ^ 2 ≤ 1 :=
    calc (‖flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ *
            (‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ / 2) ^ c) ^ 2
        = ‖flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ 2 *
            ((‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ / 2) ^ 2) ^ c := by rw [mul_pow, pow_right_comm]
      _ ≤ ‖flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ 2 *
            ‖(compactPart ε ((g : GL ι ℂ) : Matrix ι ι ℂ)).det‖ ^ c := by
          gcongr
          exact sq_le_norm_det_compactPart ε hg_form
      _ ≤ 1 := norm_flenstedJensen_sq_mul_det_compactPart_pow_le_one hg hc g
  have hle : ‖flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ *
      (‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ / 2) ^ c ≤ 1 :=
    (sq_le_one_iff₀ (by positivity)).1 hsq
  rw [← inv_div, inv_pow, ← one_div]
  exact (le_div_iff₀ (by positivity)).2 hle

/-! ### Integrability and square integrability -/

section Integrability

variable [MeasurableSpace (unitaryGroup ε)] [BorelSpace (unitaryGroup ε)]

/-- **Weighted integrability of Flensted-Jensen's function.** For a left-invariant measure `μ` on
`U(ε)` finite on compact sets, a parameter `l = 2λ` of gap `h`, and `C : ℕ` with `4 |ι|² + C < h`,
the function `g ↦ c_λ(g) * ‖g‖ ^ C` is integrable on `U(ε)`. -/
theorem integrable_flenstedJensen_mul_norm_pow
    (μ : Measure (unitaryGroup ε)) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {h C : ℕ} {l : ι → ℤ} (hg : HasGap h ε l) (hC : 4 * Fintype.card ι ^ 2 + C < h) :
    Integrable (fun g : unitaryGroup ε ↦
      flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ) *
        (‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ : ℂ) ^ C) μ := by
  by_cases hne : Nonempty ι
  · let N : ℕ := 4 * Fintype.card ι ^ 2 + 1
    have hN : (2 * Module.finrank ℝ (Matrix ι ι ℂ) : ℝ) < (N : ℝ) := by
      rw [Matrix.finrank_real_matrix_complex]
      exact_mod_cast (show 2 * (2 * Fintype.card ι ^ 2) < N by omega)
    have hint : Integrable (fun g : unitaryGroup ε ↦
        2 ^ (C + N) * ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ (-(N : ℝ))) μ :=
      (unitaryGroupOf.integrable_norm_rpow_neg μ Fock.signMatrix_mem_unitary hN).const_mul _
    refine hint.mono' (((continuous_flenstedJensen ε l).mul
        ((Complex.continuous_ofReal.comp
          (unitaryGroupOf.continuous_val.norm)).pow C)).aestronglyMeasurable)
      (.of_forall fun g ↦ ?_)
    have hnorm_pos : 0 < ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ :=
      zero_lt_one.trans_le
        (one_le_norm_val_of_mem_unitaryGroupOf Fock.signMatrix_mem_unitary g.property)
    have hdec := norm_flenstedJensen_le_pow hg (c := C + N) (by omega) g
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le]
    calc ‖flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ *
          ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ C
        ≤ (2 / ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖) ^ (C + N) *
            ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ C := by gcongr
      _ = 2 ^ (C + N) * ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ (-(N : ℝ)) := by
          rw [div_pow, Real.rpow_neg hnorm_pos.le, Real.rpow_natCast,
            pow_add ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ C N,
            mul_comm (‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ C),
            div_mul_eq_mul_div, mul_div_mul_right _ _ (pow_pos hnorm_pos C).ne', div_eq_mul_inv]
  · have : IsEmpty ι := not_nonempty_iff.1 hne
    exact ((continuous_flenstedJensen ε l).mul
      ((Complex.continuous_ofReal.comp
        (unitaryGroupOf.continuous_val.norm)).pow C)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- **Square integrability of Flensted-Jensen's function.** For a left-invariant measure `μ` on
`U(ε)` finite on compact sets, and a parameter `l = 2λ` of gap `h > 2 |ι|²`,
`c_λ ∈ L²(U(ε), μ)`. -/
theorem memLp_flenstedJensen
    (μ : Measure (unitaryGroup ε)) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {h : ℕ} {l : ι → ℤ} (hg : HasGap h ε l) (hh : 2 * Fintype.card ι ^ 2 < h) :
    MemLp (fun g : unitaryGroup ε ↦ flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_flenstedJensen ε l).aestronglyMeasurable]
  by_cases hne : Nonempty ι
  · have h2h : (2 * Module.finrank ℝ (Matrix ι ι ℂ) : ℝ) < ((2 * h : ℕ) : ℝ) := by
      rw [Matrix.finrank_real_matrix_complex]
      exact_mod_cast (show 2 * (2 * Fintype.card ι ^ 2) < 2 * h by omega)
    have hint : Integrable (fun g : unitaryGroup ε ↦
        2 ^ (2 * h) * ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ (-((2 * h : ℕ) : ℝ))) μ :=
      (unitaryGroupOf.integrable_norm_rpow_neg μ Fock.signMatrix_mem_unitary h2h).const_mul _
    refine hint.mono' (((continuous_flenstedJensen ε l).norm.pow 2).aestronglyMeasurable)
      (.of_forall fun g ↦ ?_)
    have hnorm_pos : 0 < ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ :=
      zero_lt_one.trans_le
        (one_le_norm_val_of_mem_unitaryGroupOf Fock.signMatrix_mem_unitary g.property)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖flenstedJensen ε l ((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ 2
        ≤ ((2 / ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖) ^ h) ^ 2 := by
          gcongr; exact norm_flenstedJensen_le_pow hg le_rfl g
      _ = 2 ^ (2 * h) * ‖((g : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ (-((2 * h : ℕ) : ℝ)) := by
          rw [← pow_mul, mul_comm h 2, div_pow, Real.rpow_neg hnorm_pos.le, Real.rpow_natCast,
            div_eq_mul_inv]
  · have : IsEmpty ι := not_nonempty_iff.1 hne
    exact ((continuous_flenstedJensen ε l).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end Integrability

/-! ### Positivity of the formal degree and kernel estimates -/

section Kernel

variable {n : ℕ} {ε : Fin n → ℤˣ} [MeasurableSpace (unitaryGroup ε)]

/-- **Positivity of the formal degree.** For a parameter `l = 2λ` of gap `h > 2 n²`,
the formal degree `formalDegree ε l = (∫ |c_λ|² dμ^{cd})⁻¹` is strictly positive. -/
theorem formalDegree_pos [BorelSpace (unitaryGroup ε)] {h : ℕ} {l : Fin n → ℤ}
    (hg : HasGap h ε l) (hh : 2 * n ^ 2 < h) : 0 < formalDegree ε l := by
  rw [formalDegree_def, inv_pos]
  have hmem := memLp_flenstedJensen (unitaryGroupOf.compactDualMeasure (signMatrix ε)) hg
    (by simpa using hh)
  have hint := (memLp_two_iff_integrable_sq_norm
    (continuous_flenstedJensen ε l).aestronglyMeasurable).1 hmem
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 1)
    ((continuous_flenstedJensen ε l).norm.pow 2) hint (fun _ ↦ sq_nonneg _) (by simp)

/-- For a parameter `l = 2λ` of large gap `500 n³ + A`, the formal degree is strictly positive. -/
theorem HasLargeGap.formalDegree_pos [BorelSpace (unitaryGroup ε)] {A : ℕ}
    {l : Fin n → ℤ} (hg : HasLargeGap A ε l) : 0 < formalDegree ε l := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [formalDegree_def, inv_pos]
    exact integral_pos_of_integrable_nonneg_ne_zero (x := 1)
      ((continuous_flenstedJensen ε l).norm.pow 2)
      (((continuous_flenstedJensen ε l).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (fun _ ↦ sq_nonneg _) (by simp)
  · exact DiscreteSeries.formalDegree_pos hg.hasGap (by
      have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
      simp only [Fintype.card_fin]
      nlinarith [sq_nonneg n])

/-- **Decay of the Flensted-Jensen kernel.** For a parameter `l = 2λ` of gap `h`, `c ≤ h`,
and `g ∈ U(ε)`, `‖e_λ(g)‖ * ‖g‖ ^ c ≤ formalDegree ε l * 2 ^ c`. -/
theorem norm_flenstedJensenKernel_mul_norm_pow_le {h c : ℕ} {l : Fin n → ℤ}
    (hg : HasGap h ε l) (hc : c ≤ h) (g : unitaryGroup ε) :
    ‖flenstedJensenKernel ε l ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ *
      ‖((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ ^ c ≤ formalDegree ε l * 2 ^ c := by
  by_cases hne : Nonempty (Fin n)
  · have hnorm_pos : 0 < ‖((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ :=
      zero_lt_one.trans_le
        (one_le_norm_val_of_mem_unitaryGroupOf Fock.signMatrix_mem_unitary g.property)
    rw [flenstedJensenKernel_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (formalDegree_nonneg ε l), RCLike.norm_conj, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (formalDegree_nonneg ε l)
    calc ‖flenstedJensen ε l ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ *
          ‖((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ ^ c
        ≤ (2 / ‖((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖) ^ c *
            ‖((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ ^ c := by
          gcongr; exact norm_flenstedJensen_le_pow hg hc g
      _ = 2 ^ c := by rw [div_pow, div_mul_cancel₀ _ (pow_pos hnorm_pos c).ne']
  · have : IsEmpty (Fin n) := not_nonempty_iff.1 hne
    rw [Subsingleton.elim ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) 1,
      flenstedJensenKernel_apply, flenstedJensen_one, map_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (formalDegree_nonneg ε l),
      Subsingleton.elim (1 : Matrix (Fin n) (Fin n) ℂ) 0, norm_zero]
    rcases c with _ | c
    · simp
    · rw [zero_pow (Nat.succ_ne_zero _), mul_zero]
      exact mul_nonneg (formalDegree_nonneg ε l) (by positivity)

/-- **Moment integrability of the Flensted-Jensen kernel.** For a parameter `l = 2λ` of gap `h`,
and `C : ℕ` with `4 n² + C < h`, `g ↦ ‖e_λ(g)‖ * ‖g‖ ^ C` is integrable for the compact-dual
measure on `U(ε)`. -/
theorem integrable_norm_flenstedJensenKernel_mul_norm_pow [BorelSpace (unitaryGroup ε)]
    {h C : ℕ} {l : Fin n → ℤ} (hg : HasGap h ε l) (hC : 4 * n ^ 2 + C < h) :
    Integrable (fun g : unitaryGroup ε ↦
      ‖flenstedJensenKernel ε l ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ *
        ‖((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ ^ C)
      (unitaryGroupOf.compactDualMeasure (signMatrix ε)) := by
  have hint := (integrable_flenstedJensen_mul_norm_pow
    (unitaryGroupOf.compactDualMeasure (signMatrix ε)) hg (by simpa using hC)).norm.const_mul
    (formalDegree ε l)
  refine hint.congr (.of_forall fun g ↦ ?_)
  dsimp only
  rw [flenstedJensenKernel_apply, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (formalDegree_nonneg ε l), RCLike.norm_conj, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_assoc]

/-- For a parameter `l = 2λ` of large gap `500 n³ + A`, and `C ≤ A + 1`,
`g ↦ ‖e_λ(g)‖ * ‖g‖ ^ C` is integrable for the compact-dual measure on `U(ε)`. -/
theorem HasLargeGap.integrable_norm_flenstedJensenKernel_mul_norm_pow
    [BorelSpace (unitaryGroup ε)] {A C : ℕ} {l : Fin n → ℤ} (hg : HasLargeGap A ε l)
    (hC : C ≤ A + 1) :
    Integrable (fun g : unitaryGroup ε ↦
      ‖flenstedJensenKernel ε l ((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ *
        ‖((g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ ^ C)
      (unitaryGroupOf.compactDualMeasure (signMatrix ε)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact (((continuous_flenstedJensenKernel ε l).norm).mul
      (unitaryGroupOf.continuous_val.norm.pow C)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact DiscreteSeries.integrable_norm_flenstedJensenKernel_mul_norm_pow hg.hasGap (by
      have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
      simp only [Fintype.card_fin]
      nlinarith [sq_nonneg n])

end Kernel

end TauCeti.DiscreteSeries
