/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.NormBody
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.RingTheory.Semisimple.BaseChange
import TauCeti.RingTheory.Semisimple.PositiveInvolution.RegularTrace

/-!
# The lower bound `p(D) ≥ 2 ^ m` for the norm-body invariant

Let `D` be a finite-dimensional semisimple `ℚ`-algebra of dimension `m ≥ 1`, for instance a
division algebra. In the real coordinates of any rational basis `b`, the norm region contains a
bounded symmetric convex body whose volume, multiplied by the square root of the absolute regular
discriminant of `b`, is exactly `2 ^ m`
(`Module.Basis.two_pow_card_le_sqrt_mul_regularNormBodyVolume`). For a division algebra this is
Masser and Wüstholz's inequality `p(D) ≥ 2 ^ m` for the normalized norm-body volume
(`TauCeti.two_pow_finrank_le_regularNormBodyInvariant`). Together with Minkowski's theorem in the
norm region it removes `p(D)` from the rank-one estimate for the class index of an order, which
becomes `i₁(O) ≤ √|disc O|`.

The body is a cube. The real algebra `D_ℝ = ℝ ⊗_ℚ D` is semisimple, so it has a basis `f` of
regular discriminant `±1` in which `N(x) ^ 2 ≤ (‖x‖² / m) ^ m`, with `N` the regular norm and
`‖x‖` the Euclidean norm of the coordinates
(`IsSemisimpleRing.exists_basis_abs_regularDiscr_eq_one_and_norm_sq_le`, an orthonormal basis for
a positive involution of `D_ℝ`). The open unit cube for the sup norm in the coordinates of `f`
therefore lies in the norm region and has volume `2 ^ m`; changing to the coordinates of `b`
multiplies its volume and the square root of the absolute discriminant by reciprocal factors.

Masser and Wüstholz obtain the bound from a cyclic presentation of `D` over its centre and
Hadamard's inequality at every place; here Hadamard's inequality is applied once, to the left
multiplication matrices in an orthonormal basis of `D_ℝ`, and no cyclic presentation is needed.

## References

* D. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Publ. Math. IHÉS 81
  (1995), §3, Lemma 3.3.
-/

public section

open MeasureTheory Module Set
open scoped ENNReal TensorProduct

namespace Module.Basis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cube spanned by a real basis `g` of discriminant `±1` in which the regular norm is
controlled by the Euclidean norm of the coordinates, read in the coordinates of a second basis
`c`, is an admissible body of normalized volume `2 ^ card ι`. -/
private theorem exists_volume_mul_sqrt_regularDiscr_eq {A : Type*} [Ring A] [Algebra ℝ A]
    [Nonempty ι] (g c : Basis ι ℝ A) (hg : |Algebra.regularDiscr ℝ g| = 1)
    (hnorm : ∀ x, Algebra.norm ℝ x ^ 2 ≤
      ((∑ i, g.repr x i ^ 2) / Fintype.card ι) ^ Fintype.card ι) :
    ∃ s : Set (ι → ℝ), Bornology.IsBounded s ∧ Convex ℝ s ∧ (interior s).Nonempty ∧
      (∀ x ∈ s, -x ∈ s) ∧ (∀ y ∈ s, |Algebra.norm ℝ (c.equivFun.symm y)| < 1) ∧
      ENNReal.ofReal √|Algebra.regularDiscr ℝ c| * volume s = 2 ^ Fintype.card ι := by
  -- `φ` sends the coordinates of `g` to those of `c`; the body is the image of the unit cube.
  let φ := (g.equivFun.symm.trans c.equivFun).toContinuousLinearEquiv
  have hφ (z : ι → ℝ) : c.equivFun.symm (φ z) = g.equivFun.symm z := by simp [φ]
  have hball : (interior (Metric.ball (0 : ι → ℝ) 1)).Nonempty := by
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.nonempty_ball.2 one_pos
  refine ⟨φ '' Metric.ball 0 1, φ.toContinuousLinearMap.lipschitzWith.isBounded_image
    Metric.isBounded_ball, (convex_ball 0 1).linear_image φ.toLinearEquiv.toLinearMap,
    φ.toHomeomorph.image_interior _ ▸ hball.image φ, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨-z, by simpa using hz, map_neg φ z⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz' (i : ι) : g.repr (g.equivFun.symm z) i ^ 2 < 1 := by
      rw [← g.equivFun_apply, g.equivFun.apply_symm_apply, sq_lt_one_iff_abs_lt_one,
        ← Real.norm_eq_abs]
      exact (norm_le_pi_norm z i).trans_lt (by simpa using hz)
    have hsum : (∑ i, g.repr (g.equivFun.symm z) i ^ 2) / Fintype.card ι < 1 := by
      rw [div_lt_one (by exact_mod_cast Fintype.card_pos)]
      simpa using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hz' i
    rw [hφ, ← sq_lt_one_iff_abs_lt_one]
    exact (hnorm _).trans_lt (pow_lt_one₀ (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Nat.cast_nonneg _)) hsum Fintype.card_ne_zero)
  · -- The volume picks up `|det (c.toMatrix g)|` and the discriminant `det (g.toMatrix c) ^ 2`.
    have hdet : LinearMap.det (φ : (ι → ℝ) →ₗ[ℝ] ι → ℝ) = (c.toMatrix g).det := by
      simpa [φ, LinearEquiv.coe_det, Basis.det_apply] using
        g.det_equivFun_symm_trans_equivFun c
    have hdisc : √|Algebra.regularDiscr ℝ c| = |(g.toMatrix c).det| := by
      rw [Algebra.regularDiscr_eq_det_toMatrix_sq_mul g c]
      simp [abs_mul, hg, Real.sqrt_sq_eq_abs]
    have hinv : |(g.toMatrix c).det| * |(c.toMatrix g).det| = 1 := by
      rw [← abs_mul, ← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one, abs_one]
    rw [Measure.addHaar_image_continuousLinearEquiv, Real.volume_pi_ball _ one_pos, hdet, hdisc,
      ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), hinv]
    simp [ENNReal.ofReal_pow]

variable {D : Type*} [Ring D] [Algebra ℚ D] [IsSemisimpleRing D] [Nontrivial D]

/-- **Lower bound for the norm-body volume.** For a rational basis `b` of a nontrivial
finite-dimensional semisimple `ℚ`-algebra, the supremal volume of an admissible body in the norm
region, multiplied by the square root of the absolute regular discriminant of `b`, is at least
`2 ^ card ι`. -/
theorem two_pow_card_le_sqrt_mul_regularNormBodyVolume (b : Basis ι ℚ D) :
    2 ^ Fintype.card ι ≤
      ENNReal.ofReal √|(Algebra.regularDiscr ℚ b : ℝ)| * b.regularNormBodyVolume := by
  classical
  have := Module.Finite.of_basis b
  let c := b.baseChange ℝ
  have : Nonempty ι := b.index_nonempty
  obtain ⟨f, hf, hnorm⟩ :=
    IsSemisimpleRing.exists_basis_abs_regularDiscr_eq_one_and_norm_sq_le (ℝ ⊗[ℚ] D)
  let σ := finCongr (finrank_eq_card_basis c) |>.trans (Fintype.equivFin ι).symm
  let g := f.reindex σ
  have hg : |Algebra.regularDiscr ℝ g| = 1 := by
    rw [Basis.coe_reindex, Algebra.regularDiscr_reindex, hf]
  have hgnorm (x : ℝ ⊗[ℚ] D) :
      Algebra.norm ℝ x ^ 2 ≤ ((∑ i, g.repr x i ^ 2) / Fintype.card ι) ^ Fintype.card ι := by
    rw [← finrank_eq_card_basis c, ← σ.sum_comp]
    simpa [g] using hnorm x
  obtain ⟨s, hb, hc, hi, hs, hn, hvol⟩ := exists_volume_mul_sqrt_regularDiscr_eq g c hg hgnorm
  -- `Algebra.regularDiscr_baseChange` is stated for the family `fun i ↦ 1 ⊗ₜ b i`, so identify
  -- the coerced base-changed basis with that family, pointwise by `Basis.baseChange_apply`.
  have hcoe : (c : ι → ℝ ⊗[ℚ] D) = fun i ↦ (1 : ℝ) ⊗ₜ[ℚ] b i := funext (b.baseChange_apply ℝ)
  have hdisc : (Algebra.regularDiscr ℚ b : ℝ) = Algebra.regularDiscr ℝ c := by
    rw [hcoe, Algebra.regularDiscr_baseChange, eq_ratCast]
  rw [hdisc, ← hvol]
  exact mul_le_mul_right (b.volume_le_regularNormBodyVolume hb hc hi hs
    fun y hy ↦ (b.mem_regularNormRegion y).2 (hn y hy)) _

end Module.Basis

namespace TauCeti

variable {D : Type*} [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]

/-- **Masser–Wüstholz norm-body bound.** The normalized norm-body volume of a finite-dimensional
rational division algebra `D` is at least `2 ^ dim D`. -/
theorem two_pow_finrank_le_regularNormBodyInvariant :
    (2 : ℝ) ^ finrank ℚ D ≤ regularNormBodyInvariant D := by
  classical
  let b := Module.finBasis ℚ D
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    b.regularNormBodyVolume_ne_top) b.two_pow_card_le_sqrt_mul_regularNormBodyVolume
  rw [b.regularNormBodyInvariant_eq]
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using h

end TauCeti
