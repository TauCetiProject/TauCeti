/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.DoubledParameter
public import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.CompactPart
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Analytic
import TauCeti.RepresentationTheory.DiscreteSeries.FlenstedJensen.Decay

/-!
# Polynomial decay, square integrability and formal degree of Flensted-Jensen's function

Let `ε : ι → ℤˣ` be signs, `U(ε) = TauCeti.Fock.unitaryGroup ε` the unitary group of `diag(ε)`,
and `l = 2λ` a doubled Harish-Chandra parameter of gap `h` (`TauCeti.DiscreteSeries.HasGap h ε l`).
Let `c_λ` be Flensted-Jensen's function and `a_g = Matrix.compactPart ε g`. The determinant decay
`|c_λ(g)|² · |det a_g|^c ≤ 1` for natural `c ≤ h`
(`TauCeti.DiscreteSeries.norm_flenstedJensen_sq_mul_det_compactPart_pow_le_one_of_hasGap`) and
`(‖g‖ / 2)² ≤ |det a_g|` (`Matrix.sq_le_norm_det_compactPart`) give `|c_λ(g)| · ‖g‖^c ≤ 2^c` in the
`L²` operator norm. For nonempty `ι` this is the polynomial decay `|c_λ(g)| ≤ (2 / ‖g‖)^c`.

Let `μ` be a left-invariant measure on `U(ε)` finite on compact sets. By the norm-ball covering
bound (`Matrix.unitaryGroupOf.integrable_norm_rpow_neg`), `c_λ` is square integrable for `μ` as soon
as `2 |ι|² < h`, and `g ↦ c_λ(g) ‖g‖^C` is integrable for `μ` as soon as `4 |ι|² + C < h`.

For `n` indices `Fin n`, let `deg_λ` be the formal degree, taken for the compact-dual measure
`Matrix.unitaryGroupOf.compactDualMeasure (Fock.signMatrix ε)`, and `e_λ = deg_λ · conj c_λ` the
discrete-series kernel. Then `deg_λ > 0` as soon as `2 n² < h`, and `g ↦ ‖e_λ(g)‖ ‖g‖^C` is
integrable for every `μ` as above as soon as `4 n² + C < h`. In particular, for a parameter of large
gap `500 n³ + A` (`TauCeti.DiscreteSeries.HasLargeGap A ε l`), this supplies the decay and moment
conditions of `TauCeti.CMType.isCuspKernel_prod_unitaryAt` for `e_λ`.

## Main results

* `TauCeti.DiscreteSeries.norm_flenstedJensen_mul_norm_pow_le_of_shifted_gap`,
  `TauCeti.DiscreteSeries.norm_flenstedJensen_mul_norm_pow_le`:
  `‖c_λ(g)‖ * ‖g‖ ^ c ≤ 2 ^ c`, for entries of `λ + ρ` of different signs at least `c` apart, and
  for a parameter of gap `h ≥ c`.
* `TauCeti.DiscreteSeries.norm_flenstedJensen_le_pow`: `‖c_λ(g)‖ ≤ (2 / ‖g‖) ^ c` for nonempty `ι`
  and `c ≤ h`.
* `MeasureTheory.Measure.integrable_flenstedJensen_mul_norm_pow`: `g ↦ c_λ(g) * ‖g‖ ^ C` is
  integrable for `4 |ι|² + C < h`.
* `MeasureTheory.Measure.memLp_flenstedJensen`: `c_λ ∈ L²(U(ε), μ)` for `2 |ι|² < h`.
* `TauCeti.DiscreteSeries.formalDegree_pos`, `TauCeti.DiscreteSeries.HasLargeGap.formalDegree_pos`:
  `0 < formalDegree ε l`.
* `TauCeti.DiscreteSeries.norm_flenstedJensenKernel_mul_norm_pow_le`:
  `‖e_λ(g)‖ * ‖g‖ ^ c ≤ formalDegree ε l * 2 ^ c` for `c ≤ h`.
* `MeasureTheory.Measure.integrable_norm_flenstedJensenKernel_mul_norm_pow`,
  `TauCeti.DiscreteSeries.HasLargeGap.integrable_norm_flenstedJensenKernel_mul_norm_pow`:
  `g ↦ ‖e_λ(g)‖ * ‖g‖ ^ C` is integrable, for `4 n² + C < h` and for `C ≤ A + 1` respectively.

## Provenance

Adapted from `New.DiscreteSeries.norm_dsCoeff_le_pow`,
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
open scoped Matrix.Norms.L2Operator

namespace TauCeti.DiscreteSeries

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {l : ι → ℤ}

/-! ### Polynomial decay of Flensted-Jensen's function -/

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
          norm_flenstedJensen_sq_mul_det_compactPart_pow_le_one_of_shifted_gap hl hpar hgap g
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

/-! ### Integrability and square integrability -/

section Integrability

variable [MeasurableSpace (unitaryGroup ε)] [BorelSpace (unitaryGroup ε)]
  (μ : Measure (unitaryGroup ε)) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]

/-- A continuous function on `U(ε)` decaying like `‖g‖ ^ (-N)` with `4 |ι|² < N` is integrable. -/
private theorem integrable_of_norm_mul_norm_pow_le {E : Type*} [NormedAddCommGroup E]
    {f : unitaryGroup ε → E} (hf : Continuous f) {N : ℕ} (hN : 4 * Fintype.card ι ^ 2 < N) {K : ℝ}
    (hK : ∀ g : unitaryGroup ε, ‖f g‖ * ‖g.val.val‖ ^ N ≤ K) : Integrable f μ := by
  cases isEmpty_or_nonempty ι
  · exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hN' : (2 * Module.finrank ℝ (Matrix ι ι ℂ) : ℝ) < N := by
    rw [Matrix.finrank_real_matrix_complex]
    exact_mod_cast (by omega : 2 * (2 * Fintype.card ι ^ 2) < N)
  refine ((unitaryGroupOf.integrable_norm_rpow_neg μ Fock.signMatrix_mem_unitary hN').const_mul
    K).mono' hf.aestronglyMeasurable (.of_forall fun g ↦ ?_)
  have hnorm : 0 < ‖g.val.val‖ := zero_lt_one.trans_le
    (one_le_norm_val_of_mem_unitaryGroupOf Fock.signMatrix_mem_unitary g.property)
  rw [Real.rpow_neg hnorm.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hnorm N)]
  exact hK g

/-- **Weighted integrability of Flensted-Jensen's function.** For a left-invariant measure `μ` on
`U(ε)` finite on compact sets, a parameter `l = 2λ` of gap `h`, and `C : ℕ` with `4 |ι|² + C < h`,
the function `g ↦ c_λ(g) * ‖g‖ ^ C` is integrable on `U(ε)`. -/
theorem _root_.MeasureTheory.Measure.integrable_flenstedJensen_mul_norm_pow
    {h C : ℕ} (hg : HasGap h ε l) (hC : 4 * Fintype.card ι ^ 2 + C < h) :
    Integrable (fun g : unitaryGroup ε ↦
      flenstedJensen ε l g.val.val * (‖g.val.val‖ : ℂ) ^ C) μ := by
  refine integrable_of_norm_mul_norm_pow_le μ (N := h - C) (K := 2 ^ h)
    ((continuous_flenstedJensen ε l).mul
      ((Complex.continuous_ofReal.comp unitaryGroupOf.continuous_val.norm).pow C))
    (by omega) fun g ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, norm_norm, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (by omega)]
  exact norm_flenstedJensen_mul_norm_pow_le hg le_rfl g

/-- **Square integrability of Flensted-Jensen's function.** For a left-invariant measure `μ` on
`U(ε)` finite on compact sets, and a parameter `l = 2λ` of gap `h > 2 |ι|²`,
`c_λ ∈ L²(U(ε), μ)`. -/
theorem _root_.MeasureTheory.Measure.memLp_flenstedJensen
    {h : ℕ} (hg : HasGap h ε l) (hh : 2 * Fintype.card ι ^ 2 < h) :
    MemLp (fun g : unitaryGroup ε ↦ flenstedJensen ε l g.val.val) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_flenstedJensen ε l).aestronglyMeasurable]
  refine integrable_of_norm_mul_norm_pow_le μ (N := h * 2) (K := (2 ^ h) ^ 2)
    ((continuous_flenstedJensen ε l).norm.pow 2) (by omega) fun g ↦ ?_
  rw [norm_pow, norm_norm, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (norm_flenstedJensen_mul_norm_pow_le hg le_rfl g) 2

end Integrability

/-! ### Positivity of the formal degree and kernel estimates -/

section Kernel

variable {n : ℕ} {ε : Fin n → ℤˣ} {l : Fin n → ℤ} [MeasurableSpace (unitaryGroup ε)]

/-- **Positivity of the formal degree.** For a parameter `l = 2λ` of gap `h > 2 n²`,
the formal degree `formalDegree ε l = (∫ |c_λ|² dμ^{cd})⁻¹` is strictly positive. -/
theorem formalDegree_pos [BorelSpace (unitaryGroup ε)] {h : ℕ}
    (hg : HasGap h ε l) (hh : 2 * n ^ 2 < h) : 0 < formalDegree ε l := by
  rw [formalDegree_def, inv_pos]
  have hmem := (unitaryGroupOf.compactDualMeasure (signMatrix ε)).memLp_flenstedJensen hg
    (by simpa using hh)
  have hint := (memLp_two_iff_integrable_sq_norm
    (continuous_flenstedJensen ε l).aestronglyMeasurable).1 hmem
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 1)
    ((continuous_flenstedJensen ε l).norm.pow 2) hint (fun _ ↦ sq_nonneg _) (by simp)

/-- A parameter of large gap `500 n³ + A` has a gap exceeding `4 n² + C` for every `C ≤ A + 1`:
the gap `500 n³ + A` itself for `n ≠ 0`, and any gap at all for `n = 0`. -/
private theorem HasLargeGap.exists_hasGap_lt {A C : ℕ} (hg : HasLargeGap A ε l) (hC : C ≤ A + 1) :
    ∃ h, HasGap h ε l ∧ 4 * n ^ 2 + C < h := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨C + 1, ⟨hg.hasGap.injective, finZeroElim, finZeroElim⟩, by simp⟩
  · refine ⟨_, hg.hasGap, ?_⟩
    rw [Fintype.card_fin]
    nlinarith [Nat.pow_le_pow_right hn (show 2 ≤ 3 by norm_num), Nat.pow_pos (n := 2) hn]

/-- For a parameter `l = 2λ` of large gap `500 n³ + A`, the formal degree is strictly positive. -/
theorem HasLargeGap.formalDegree_pos [BorelSpace (unitaryGroup ε)] {A : ℕ}
    (hg : HasLargeGap A ε l) : 0 < formalDegree ε l := by
  obtain ⟨h, hgap, hlt⟩ := hg.exists_hasGap_lt (Nat.zero_le _)
  exact DiscreteSeries.formalDegree_pos hgap (by omega)

/-- **Decay of the Flensted-Jensen kernel.** For a parameter `l = 2λ` of gap `h`, a natural number
`c ≤ h`, and `g ∈ U(ε)`, `‖e_λ(g)‖ * ‖g‖ ^ c ≤ formalDegree ε l * 2 ^ c`. -/
theorem norm_flenstedJensenKernel_mul_norm_pow_le {h c : ℕ}
    (hg : HasGap h ε l) (hc : c ≤ h) (g : unitaryGroup ε) :
    ‖flenstedJensenKernel ε l g.val.val‖ * ‖g.val.val‖ ^ c ≤ formalDegree ε l * 2 ^ c := by
  rw [flenstedJensenKernel_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (formalDegree_nonneg ε l), RCLike.norm_conj, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_flenstedJensen_mul_norm_pow_le hg hc g)
    (formalDegree_nonneg ε l)

/-- **Moment integrability of the Flensted-Jensen kernel.** For a left-invariant measure `μ` on
`U(ε)` finite on compact sets, a parameter `l = 2λ` of gap `h`, and `C : ℕ` with `4 n² + C < h`,
the function `g ↦ ‖e_λ(g)‖ * ‖g‖ ^ C` is integrable on `U(ε)`. -/
theorem _root_.MeasureTheory.Measure.integrable_norm_flenstedJensenKernel_mul_norm_pow
    [BorelSpace (unitaryGroup ε)] (μ : Measure (unitaryGroup ε)) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] {h C : ℕ} (hg : HasGap h ε l) (hC : 4 * n ^ 2 + C < h) :
    Integrable (fun g : unitaryGroup ε ↦
      ‖flenstedJensenKernel ε l g.val.val‖ * ‖g.val.val‖ ^ C) μ := by
  have hint := (μ.integrable_flenstedJensen_mul_norm_pow hg (by simpa using hC)).norm.const_mul
    ‖(formalDegree ε l : ℂ)‖
  simpa only [flenstedJensenKernel_apply, norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real,
    norm_norm, mul_assoc] using hint

/-- For a parameter `l = 2λ` of large gap `500 n³ + A`, `C ≤ A + 1`, and a left-invariant measure
`μ` on `U(ε)` finite on compact sets, `g ↦ ‖e_λ(g)‖ * ‖g‖ ^ C` is integrable on `U(ε)`. -/
theorem HasLargeGap.integrable_norm_flenstedJensenKernel_mul_norm_pow
    [BorelSpace (unitaryGroup ε)] {A C : ℕ} (hg : HasLargeGap A ε l) (hC : C ≤ A + 1)
    (μ : Measure (unitaryGroup ε)) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] :
    Integrable (fun g : unitaryGroup ε ↦
      ‖flenstedJensenKernel ε l g.val.val‖ * ‖g.val.val‖ ^ C) μ := by
  obtain ⟨h, hgap, hlt⟩ := hg.exists_hasGap_lt hC
  exact μ.integrable_norm_flenstedJensenKernel_mul_norm_pow hgap hlt

end Kernel

end TauCeti.DiscreteSeries
