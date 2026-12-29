/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Norm
public import TauCeti.RepresentationTheory.Compact.PeterWeyl
public import TauCeti.RepresentationTheory.SU2.MatrixElement.Basic

/-!
# Schur orthogonality and Plancherel for the matrix elements of `SU(2)`

The matrix elements `D^j_{m'm}` (`TauCeti.SU2.matrixElement`) of the unitary models of spin
`j = d / 2` are, up to complex conjugation, the matrix coefficients of a skeleton of the unitary
dual of `SU(2)` (`TauCeti.SU2.isIrrepSkeleton_irrepModel`). This file reads the general Schur
orthogonality relations and the Peter–Weyl theorem in these coordinates, for the normalized Haar
measure `haarProb SU2`.

* Schur orthogonality: `∫ D^j_{m'm} conj D^{j'}_{n'n} = δ_{jj'} δ_{m'n'} δ_{mn} / (2j + 1)`.
* Plancherel: for `f ∈ L²(SU(2))`, `∫ |f|² = Σ_{j,m',m} (2j + 1) |∫ f conj D^j_{m'm}|²`.

The Peter–Weyl basis is made of the matrix coefficients `g ↦ ⟪T(g) e_m, e_{m'}⟫`, which are the
conjugates `conj D_{m'm}` (`TauCeti.SU2.inner_unitaryModel_single_single`). Its Fourier
coefficients of `f` are therefore the integrals of `f` against `D_{m'm}`, not against its
conjugate; Plancherel in the form above is Parseval for `conj f`, whose `L²` norm is that of `f`.

## Main results

* `TauCeti.SU2.integrable_matrixElement_mul_conj`: the products `D^j_{m'm} conj D^{j'}_{n'n}`
  are integrable.
* `TauCeti.SU2.integral_matrixElement_mul_conj`: Schur orthogonality of the matrix elements.
* `TauCeti.SU2.integral_normSq_apply_zero_zero_pow`: the Haar moments `∫ |g₀₀|^{2n} = (n + 1)⁻¹`.
* `TauCeti.SU2.hasSum_plancherel`: the Plancherel formula on `SU(2)` in matrix elements.
* `TauCeti.SU2.eq_zero_of_forall_integral_mul_conj_matrixElement_eq_zero`: a continuous function
  orthogonal to every matrix element vanishes.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957,
  (4.6.1), p. 62: the orthogonality of the `D^j`.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.10.1, pp. 364–365: orthogonality; §6.10.2, (1)–(4), pp. 366–367: the
  Plancherel formula.
* J. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, (8.3.7)–(8.3.8),
  p. 292, and §8.6, (8.6.1), p. 301.
-/

public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace TauCeti

namespace SU2

/-- The product of a matrix element of spin `d / 2` and the conjugate of one of spin `d' / 2` is
integrable for every measure that is finite on compact sets, such as the normalized Haar measure
`haarProb SU2`. -/
theorem integrable_matrixElement_mul_conj (d d' : ℕ) (i k : Fin (d + 1))
    (i' k' : Fin (d' + 1)) (μ : Measure SU2) [IsFiniteMeasureOnCompacts μ] :
    Integrable (fun g ↦ matrixElement d i k g * conj (matrixElement d' i' k' g)) μ := by
  have hc : Continuous fun g ↦ matrixElement d i k g * conj (matrixElement d' i' k' g) := by
    simp only [matrixElement_eq_conj_matrixCoeff, Complex.conj_conj]
    exact (Complex.continuous_conj.comp (ContinuousMap.continuous _)).mul
      (ContinuousMap.continuous _)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Schur orthogonality of the matrix elements of `SU(2)`.** For the normalized Haar measure,
`∫ D^j_{m'm} conj D^{j'}_{n'n} = δ_{jj'} δ_{m'n'} δ_{mn} / (2j + 1)`, where `j = d / 2`,
`j' = d' / 2`, `m' = i - d / 2`, `m = k - d / 2`, `n' = i' - d' / 2` and `n = k' - d' / 2`. -/
theorem integral_matrixElement_mul_conj (d d' : ℕ) (i k : Fin (d + 1)) (i' k' : Fin (d' + 1)) :
    ∫ g, matrixElement d i k g * conj (matrixElement d' i' k' g) ∂haarProb SU2 =
      if d = d' ∧ (i : ℕ) = i' ∧ (k : ℕ) = k' then ((d + 1 : ℕ) : ℂ)⁻¹ else 0 := by
  by_cases hd : d = d'
  · subst hd
    have h := ContRepresentation.schur_orthogonality_basis (unitaryModel d)
      (continuous_unitaryModel d) (isUnitary_unitaryModel d) (isIrreducible_unitaryModel d)
      (EuclideanSpace.basisFun (Fin (d + 1)) ℂ) i k i' k'
    simp only [ContRepresentation.inner_matrixCoeffLp, EuclideanSpace.basisFun_apply,
      inner_unitaryModel_single_single, Complex.conj_conj] at h
    simp_rw [mul_comm (matrixElement d i k _), h, true_and, Fin.val_inj]
    split_ifs <;> simp_all
  · have h := ContRepresentation.schur_orthogonality (unitaryModel d)
      (continuous_unitaryModel d) (unitaryModel d') (continuous_unitaryModel d')
      (isUnitary_unitaryModel d') (isIrreducible_unitaryModel d) (isIrreducible_unitaryModel d')
      (isIrrepSkeleton_irrepModel.pairwise_isEmpty_equiv hd) (EuclideanSpace.single k 1)
      (EuclideanSpace.single i 1) (EuclideanSpace.single k' 1) (EuclideanSpace.single i' 1)
    simp only [ContRepresentation.inner_matrixCoeffLp, inner_unitaryModel_single_single,
      Complex.conj_conj] at h
    simp_rw [mul_comm (matrixElement d i k _), h, hd, false_and, ite_false]

/-- **The Haar moments of the top-left entry.** For the normalized Haar measure of `SU(2)`,
`∫ |g₀₀|^{2n} = (n + 1)⁻¹`. -/
theorem integral_normSq_apply_zero_zero_pow (n : ℕ) :
    ∫ g, Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ^ n ∂haarProb SU2 =
      ((n : ℝ) + 1)⁻¹ := by
  have h := integral_matrixElement_mul_conj n n (Fin.last n) (Fin.last n) (Fin.last n)
    (Fin.last n)
  simp only [matrixElement_last_last, Complex.mul_conj, and_self, ite_true] at h
  rw [integral_complex_ofReal] at h
  simp only [map_pow] at h
  apply Complex.ofReal_injective
  rw [h]
  norm_num

/-- The Fourier coefficient of `conj f` in the Peter–Weyl basis of the skeleton `irrepModel` at
the normalized matrix coefficient of `(d, k, i)` is `conj (√(d + 1) ∫ f conj D_{ik})`. -/
private theorem peterWeylCoeff_toLp_star {f : SU2 → ℂ} (hf : MemLp f 2 (haarProb SU2))
    (x : Σ d : ℕ, Fin (d + 1) × Fin (d + 1)) :
    peterWeylCoeff irrepModel (hf.star.toLp (star f)) x =
      conj ((Real.sqrt (x.1 + 1 : ℕ) : ℂ) *
        ∫ g, f g * conj (matrixElement x.1 x.2.2 x.2.1 g) ∂haarProb SU2) := by
  rw [peterWeylCoeff_def irrepModel _ x, ← integral_const_mul, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [hf.star.coeFn_toLp] with g hg
  rw [hg, ContRepresentation.matrixCoeff_apply, IrrepModel.basis_def,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
  -- `irrepModel` is exposed so that `(irrepModel d).dim` unfolds to `d + 1` and
  -- `(irrepModel d).rep` to `unitaryModel d`; the indices still carry the type
  -- `Fin (irrepModel d).dim`, which only `change` can restate as `Fin (d + 1)`
  change conj ((Real.sqrt (x.1 + 1 : ℕ) : ℂ) *
      ⟪unitaryModel x.1 g (EuclideanSpace.single x.2.1 1), EuclideanSpace.single x.2.2 1⟫_ℂ) *
    star f g = _
  rw [inner_unitaryModel_single_single, Pi.star_apply, Complex.star_def]
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

/-- **The Plancherel formula on `SU(2)`.** For `f ∈ L²(SU(2))` and the normalized Haar measure,
`∫ |f|² = Σ_{j,m',m} (2j + 1) |∫ f conj D^j_{m'm}|²`, the sum running over all spins `j = d / 2`
and all magnetic quantum numbers `m' = i - d / 2`, `m = k - d / 2`. -/
theorem hasSum_plancherel (f : SU2 → ℂ) (hf : MemLp f 2 (haarProb SU2)) :
    HasSum (fun x : Σ d : ℕ, Fin (d + 1) × Fin (d + 1) ↦
        ((x.1 + 1 : ℕ) : ℝ) *
          ‖∫ g, f g * conj (matrixElement x.1 x.2.1 x.2.2 g) ∂haarProb SU2‖ ^ 2)
      (∫ g, ‖f g‖ ^ 2 ∂haarProb SU2) := by
  -- Parseval for `conj f` in the Peter–Weyl basis of the skeleton `irrepModel`
  have hP : HasSum (fun x : Σ d : ℕ, Fin (d + 1) × Fin (d + 1) ↦
      ‖peterWeylCoeff irrepModel (hf.star.toLp (star f)) x‖ ^ 2)
      (‖hf.star.toLp (star f)‖ ^ 2) :=
    hasSum_norm_sq_peterWeylCoeff isIrrepSkeleton_irrepModel _
  have hcoeff (x : Σ d : ℕ, Fin (d + 1) × Fin (d + 1)) :
      ‖peterWeylCoeff irrepModel (hf.star.toLp (star f)) x‖ ^ 2 =
        ((x.1 + 1 : ℕ) : ℝ) *
          ‖∫ g, f g * conj (matrixElement x.1 x.2.2 x.2.1 g) ∂haarProb SU2‖ ^ 2 := by
    rw [peterWeylCoeff_toLp_star hf x, Complex.norm_conj, norm_mul, Complex.norm_real,
      mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [funext hcoeff, hf.star.norm_toLp_sq] at hP
  -- the basis is indexed by `(d, k, i)`; exchange the two magnetic indices
  rw [← (Equiv.sigmaCongrRight fun _ ↦ Equiv.prodComm _ _).hasSum_iff]
  convert hP using 1
  · -- the reindexing sends `⟨d, (i, k)⟩` to `⟨d, (k, i)⟩` by definition; `simp` cannot rewrite
    -- the projections, since the indices' types depend on the first component
    funext ⟨d, i, k⟩
    rfl
  · simp

/-- **Completeness of the matrix elements.** A continuous function on `SU(2)` whose integrals
against every conjugate matrix element `conj D^j_{m'm}` vanish is identically zero. -/
theorem eq_zero_of_forall_integral_mul_conj_matrixElement_eq_zero {f : SU2 → ℂ}
    (hf : Continuous f)
    (h : ∀ (d : ℕ) (i k : Fin (d + 1)),
      ∫ g, f g * conj (matrixElement d i k g) ∂haarProb SU2 = 0) :
    f = 0 := by
  have hL : MemLp f 2 (haarProb SU2) := hf.memLp_of_hasCompactSupport (.of_compactSpace f)
  have h0 : ∫ g, ‖f g‖ ^ 2 ∂haarProb SU2 = 0 :=
    (hasSum_plancherel f hL).unique (by simp [h])
  have hc : Continuous fun g ↦ ‖f g‖ ^ 2 := by fun_prop
  rw [integral_eq_zero_iff_of_nonneg (fun g ↦ by positivity)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))] at h0
  funext g
  have hg := congrFun ((Continuous.ae_eq_iff_eq _ hc continuous_zero).1 h0) g
  simpa using hg

end SU2

end TauCeti
