/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.MatrixCoefficient.HilbertBasis
public import TauCeti.RepresentationTheory.SU11.PrincipalSeries
import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.IntegralDegree
import TauCeti.RepresentationTheory.SU11.MatrixElement

/-!
# The finite-dimensional subrepresentation of the principal series at degree `N/2`

Let `ℓ = N/2` with `N ∈ ℕ` and `e = N mod 2`. In the principal series
`TauCeti.SU11.principalSeries ℓ e` of `SU(1,1)` on `L²` of the circle, the character
`e^{inθ}` has weight `m = n - e/2`, and the weights `m` with `|m| ≤ ℓ` are those of the `N + 1`
integers `n` with `-⌊N/2⌋ ≤ n ≤ ⌈N/2⌉` (`TauCeti.SU11.finiteWeights N`,
`TauCeti.SU11.mem_finiteWeights_iff`).

The span of these `N + 1` characters (`TauCeti.SU11.finiteSpan N`) is invariant under
`principalSeries ℓ e` (`TauCeti.SU11.principalSeries_apply_mem_finiteSpan`), and has dimension
`2ℓ + 1 = N + 1` (`TauCeti.SU11.finrank_finiteSpan`). So the principal series has the
`(N + 1)`-dimensional subrepresentation `TauCeti.SU11.finitePrincipalSeries N`.

The invariance comes from the matrix elements: in Euler angles
`D_{m'm}(g(α, t, γ)) = e^{i(m'α + mγ)} 𝔓^ℓ_{m'm}(cosh t)`
(`TauCeti.SU11.principalSeries_matrixElement_euler_eq`), and `𝔓^ℓ_{m'm}(cosh t) = 0` when
`|m| ≤ ℓ < |m'|` (`TauCeti.SU11.boostMatrixElement_eq_zero_of_lt`). As every element of `SU(1,1)`
has Euler angles, `D_{m'm}(g) = 0` for all `g` in that range
(`TauCeti.SU11.principalSeries_matrixElement_eq_zero`), and the expansion of `T(g) e^{inθ}` in the
trigonometric basis is a finite sum over `finiteWeights N`.

## Main definitions

* `TauCeti.SU11.finiteWeights N`: the indices `n` of the characters `e^{inθ}` with weight
  `|n - e/2| ≤ N/2`.
* `TauCeti.SU11.finiteSpan N`: the span of these characters in `L²` of the circle.
* `TauCeti.SU11.finitePrincipalSeries N`: the restriction of `principalSeries (N/2) (N mod 2)` to
  `finiteSpan N`.

## Main results

* `TauCeti.SU11.mem_finiteWeights_iff`: `n ∈ finiteWeights N` exactly when `|n - e/2| ≤ N/2`.
* `TauCeti.SU11.principalSeries_matrixElement_eq_zero`: `D_{m'm}(g) = 0` for `|m| ≤ ℓ < |m'|`.
* `TauCeti.SU11.principalSeries_apply_mem_finiteSpan`: `finiteSpan N` is invariant.
* `TauCeti.SU11.finrank_finiteSpan`: `finiteSpan N` has dimension `N + 1`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 1, Kluwer, 1991, §6.5.6 (1)–(4), pp. 320–321, and §6.5.3 (4), p. 314.
-/

public noncomputable section

open AddCircle Complex ContRepresentation MeasureTheory
open scoped Real

namespace TauCeti.SU11

local instance finiteSpanTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The indices `n` of the characters `e^{inθ}` whose weight `m = n - e/2`, `e = N mod 2`, satisfies
`|m| ≤ N/2`: the `N + 1` integers from `-⌊N/2⌋` to `⌈N/2⌉`. -/
def finiteWeights (N : ℕ) : Finset ℤ :=
  Finset.Icc (-((N : ℤ) / 2)) (((N : ℤ) + 1) / 2)

/-- Unfold `finiteWeights N` to the integer interval `[-⌊N/2⌋, ⌈N/2⌉]`. -/
theorem finiteWeights_def (N : ℕ) :
    finiteWeights N = Finset.Icc (-((N : ℤ) / 2)) (((N : ℤ) + 1) / 2) :=
  (rfl)

/-- `finiteWeights N` has `N + 1` elements. -/
@[simp]
theorem card_finiteWeights (N : ℕ) : (finiteWeights N).card = N + 1 := by
  rw [finiteWeights_def, Int.card_Icc]
  omega

/-- An index `n` lies in `finiteWeights N` exactly when its weight `m = n - e/2`, `e = N mod 2`,
satisfies `|m| ≤ N/2`. -/
theorem mem_finiteWeights_iff {N : ℕ} {n : ℤ} :
    n ∈ finiteWeights N ↔ |(n : ℝ) - (N % 2 : ℕ) / 2| ≤ N / 2 := by
  have h : |(n : ℝ) - (N % 2 : ℕ) / 2| = |((2 * n - (N % 2 : ℕ) : ℤ) : ℝ)| / 2 := by
    rw [← abs_two, ← abs_div, abs_two]
    congr 1
    rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    ring
  rw [h, div_le_div_iff_of_pos_right two_pos, ← Int.cast_abs, ← Int.cast_natCast N, Int.cast_le,
    abs_le, finiteWeights_def, Finset.mem_Icc]
  omega

/-- The span in `L²` of the circle of the characters `e^{inθ}` with `n ∈ finiteWeights N`. -/
def finiteSpan (N : ℕ) : Submodule ℂ (Lp ℂ 2 (haarAddCircle (T := 2 * π))) :=
  Submodule.span ℂ (AddCircle.fourierLp 2 '' (finiteWeights N : Set ℤ))

/-- Unfold `finiteSpan N` to the span of the characters indexed by `finiteWeights N`. -/
theorem finiteSpan_def (N : ℕ) :
    finiteSpan N = Submodule.span ℂ (AddCircle.fourierLp 2 '' (finiteWeights N : Set ℤ)) :=
  (rfl)

/-- The characters `e^{inθ}` with `n ∈ finiteWeights N` lie in `finiteSpan N`. -/
theorem fourierLp_mem_finiteSpan {N : ℕ} {n : ℤ} (hn : n ∈ finiteWeights N) :
    AddCircle.fourierLp 2 n ∈ finiteSpan N :=
  Submodule.subset_span ⟨n, hn, rfl⟩

/-- `finiteSpan N` has dimension `N + 1`. -/
@[simp]
theorem finrank_finiteSpan (N : ℕ) : Module.finrank ℂ (finiteSpan N) = N + 1 := by
  have h : LinearIndependent ℂ fun n : (finiteWeights N : Set ℤ) ↦
      AddCircle.fourierLp (T := 2 * π) 2 (n : ℤ) :=
    AddCircle.orthonormal_fourier.linearIndependent.comp _ Subtype.val_injective
  rw [finiteSpan_def, Set.image_eq_range, finrank_span_eq_card h]
  simp

instance (N : ℕ) : FiniteDimensional ℂ (finiteSpan N) :=
  FiniteDimensional.span_of_finite ℂ ((finiteWeights N).finite_toSet.image _)

/-- **Vanishing of matrix elements at degree `N/2`.** For `ℓ = N/2`, `e = N mod 2` and weights
`m = n - e/2`, `m' = n' - e/2`, the matrix element `D_{m'm}(g)` of `principalSeries ℓ e` vanishes
for every `g` when `|m| ≤ ℓ < |m'|`. -/
theorem principalSeries_matrixElement_eq_zero (N : ℕ) {n' n : ℤ} (hn' : n' ∉ finiteWeights N)
    (hn : n ∈ finiteWeights N) (g : SU11) :
    matrixElement (principalSeries ((N : ℂ) / 2) (Fin.ofNat 2 N))
      (AddCircle.fourierBasis (T := 2 * π)) n' n g = 0 := by
  obtain ⟨α, t, γ, -, -, -, rfl⟩ := exists_euler_eq g
  -- Write the weights as `N/2 + a`, `N/2 + b` with `a = n' - ⌈N/2⌉` and `b = n - ⌈N/2⌉`.
  have h2 : ((((N : ℤ) + 1) / 2 : ℤ) : ℝ) = N / 2 + (N % 2 : ℕ) / 2 := by
    have h := congrArg (Int.cast : ℤ → ℝ)
      (by omega : (((N : ℤ) + 1) / 2) * 2 = N + ((N % 2 : ℕ) : ℤ))
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat] at h
    linarith
  have hw (k : ℤ) : (k : ℝ) - (N % 2 : ℕ) / 2 = N / 2 + ((k - ((N : ℤ) + 1) / 2 : ℤ) : ℝ) := by
    rw [Int.cast_sub, h2]
    ring
  rw [principalSeries_matrixElement_euler_eq, Fin.val_ofNat, hw, hw,
    boostMatrixElement_eq_zero_of_lt N _ _ t, mul_zero]
  · rw [← hw]
    exact mem_finiteWeights_iff.mp hn
  · rw [← hw]
    exact lt_of_not_ge (mt mem_finiteWeights_iff.mpr hn')

/-- `principalSeries (N/2) (N mod 2)` maps every character `e^{inθ}` with `n ∈ finiteWeights N`
into `finiteSpan N`. -/
theorem principalSeries_fourierLp_mem_finiteSpan (N : ℕ) (g : SU11) {n : ℤ}
    (hn : n ∈ finiteWeights N) :
    principalSeries ((N : ℂ) / 2) (Fin.ofNat 2 N) g (AddCircle.fourierLp 2 n) ∈ finiteSpan N := by
  set b := AddCircle.fourierBasis (T := 2 * π)
  set v := principalSeries ((N : ℂ) / 2) (Fin.ofNat 2 N) g (AddCircle.fourierLp 2 n)
  -- The expansion of `v` in the trigonometric basis is a finite sum over `finiteWeights N`.
  have hsum : HasSum (fun n' ↦ b.repr v n' • b n') (∑ n' ∈ finiteWeights N, b.repr v n' • b n') :=
    hasSum_sum_of_ne_finset_zero fun n' hn' ↦ by
      have hD : b.repr v n' =
          matrixElement (principalSeries ((N : ℂ) / 2) (Fin.ofNat 2 N)) b n' n g := by
        rw [b.repr_apply_apply, matrixElement_def, AddCircle.coe_fourierBasis]
      rw [hD, principalSeries_matrixElement_eq_zero N hn' hn, zero_smul]
  rw [← hsum.unique (b.hasSum_repr v)]
  exact Submodule.sum_mem _ fun n' hn' ↦ Submodule.smul_mem _ _ <| by
    rw [AddCircle.coe_fourierBasis]
    exact fourierLp_mem_finiteSpan hn'

/-- **Invariance.** `finiteSpan N` is invariant under `principalSeries (N/2) (N mod 2)`. -/
theorem principalSeries_apply_mem_finiteSpan (N : ℕ) (g : SU11) {f : Lp ℂ 2 haarAddCircle}
    (hf : f ∈ finiteSpan N) : principalSeries ((N : ℂ) / 2) (Fin.ofNat 2 N) g f ∈ finiteSpan N := by
  have h : finiteSpan N ≤
      (finiteSpan N).comap (principalSeries ((N : ℂ) / 2) (Fin.ofNat 2 N) g).toLinearMap :=
    Submodule.span_le.mpr <| Set.image_subset_iff.mpr fun n hn ↦
      principalSeries_fourierLp_mem_finiteSpan N g hn
  exact h hf

/-- The `(N + 1)`-dimensional subrepresentation of `principalSeries (N/2) (N mod 2)` on
`finiteSpan N`. -/
def finitePrincipalSeries (N : ℕ) : ContRepresentation ℂ SU11 (finiteSpan N) :=
  (principalSeries ((N : ℂ) / 2) (Fin.ofNat 2 N)).subrepresentation _ fun g _ ↦
    principalSeries_apply_mem_finiteSpan N g

/-- `finitePrincipalSeries N` acts on `finiteSpan N` by `principalSeries (N/2) (N mod 2)`. -/
@[simp]
theorem coe_finitePrincipalSeries_apply (N : ℕ) (g : SU11) (f : finiteSpan N) :
    (finitePrincipalSeries N g f : Lp ℂ 2 haarAddCircle) =
      principalSeries ((N : ℂ) / 2) (Fin.ofNat 2 N) g f :=
  coe_subrepresentation_apply g f

end TauCeti.SU11
