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
integers `n` with `-⌊N/2⌋ ≤ n ≤ ⌈N/2⌉` (`TauCeti.SU11.finiteIndices N`,
`TauCeti.SU11.mem_finiteIndices_iff`).

The span of these `N + 1` characters (`TauCeti.SU11.finiteSpan N`) is invariant under
`principalSeries ℓ e` (`TauCeti.SU11.principalSeries_apply_mem_finiteSpan`), and has dimension
`2ℓ + 1 = N + 1` (`TauCeti.SU11.finrank_finiteSpan`). So the principal series has the
`(N + 1)`-dimensional subrepresentation `TauCeti.SU11.finitePrincipalSeries N`.

The invariance comes from the matrix elements: in Euler angles
`D_{m'm}(g(α, t, γ)) = e^{i(m'α + mγ)} 𝔓^ℓ_{m'm}(cosh t)`
(`TauCeti.SU11.principalSeries_matrixElement_euler_eq`), and `𝔓^ℓ_{m'm}(cosh t) = 0` when
`|m| ≤ ℓ < |m'|` (`TauCeti.SU11.boostMatrixElement_eq_zero_of_lt`). As every element of `SU(1,1)`
has Euler angles, `D_{m'm}(g) = 0` for all `g` in that range
(`TauCeti.SU11.principalSeries_matrixElement_eq_zero_of_notMem_finiteIndices`), and the expansion of
`T(g) e^{inθ}` in the trigonometric basis is a finite sum over `finiteIndices N`.

## Main definitions

* `TauCeti.SU11.finiteIndices N`: the indices `n` of the characters `e^{inθ}` with weight
  `|n - e/2| ≤ N/2`.
* `TauCeti.SU11.finiteSpan N`: the span of these characters in `L²` of the circle.
* `TauCeti.SU11.finiteSpanBasis N`: the basis of Fourier characters indexed by `finiteIndices N`.
* `TauCeti.SU11.finitePrincipalSeries N`: the restriction of `principalSeries (N/2) (N mod 2)` to
  `finiteSpan N`.

## Main results

* `TauCeti.SU11.mem_finiteIndices_iff`: `n ∈ finiteIndices N` exactly when `|n - e/2| ≤ N/2`.
* `TauCeti.SU11.principalSeries_matrixElement_eq_zero_of_notMem_finiteIndices`:
  `D_{m'm}(g) = 0` for `|m| ≤ ℓ < |m'|`.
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
def finiteIndices (N : ℕ) : Finset ℤ :=
  Finset.Icc (-((N : ℤ) / 2)) (((N : ℤ) + 1) / 2)

/-- Unfold `finiteIndices N` to the integer interval `[-⌊N/2⌋, ⌈N/2⌉]`. -/
theorem finiteIndices_def (N : ℕ) :
    finiteIndices N = Finset.Icc (-((N : ℤ) / 2)) (((N : ℤ) + 1) / 2) :=
  (rfl)

/-- `finiteIndices N` has `N + 1` elements. -/
@[simp]
theorem card_finiteIndices (N : ℕ) : (finiteIndices N).card = N + 1 := by
  rw [finiteIndices_def, Int.card_Icc]
  omega

/-- An index `n` lies in `finiteIndices N` exactly when its weight `m = n - e/2`, `e = N mod 2`,
satisfies `|m| ≤ N/2`. -/
theorem mem_finiteIndices_iff {N : ℕ} {n : ℤ} :
    n ∈ finiteIndices N ↔ |(n : ℝ) - (N % 2 : ℕ) / 2| ≤ N / 2 := by
  have h : (n : ℝ) - (N % 2 : ℕ) / 2 = ((2 * n - (N % 2 : ℕ) : ℤ) : ℝ) / 2 := by
    push_cast [-Int.natCast_emod]
    ring
  rw [h, abs_div, abs_two, div_le_div_iff_of_pos_right two_pos, finiteIndices_def, Finset.mem_Icc]
  norm_cast
  rw [abs_le]
  omega

/-- The span in `L²` of the circle of the characters `e^{inθ}` with `n ∈ finiteIndices N`. -/
def finiteSpan (N : ℕ) : Submodule ℂ (Lp ℂ 2 (haarAddCircle (T := 2 * π))) :=
  Submodule.span ℂ (AddCircle.fourierLp 2 '' (finiteIndices N : Set ℤ))

/-- Unfold `finiteSpan N` to the span of the characters indexed by `finiteIndices N`. -/
theorem finiteSpan_def (N : ℕ) :
    finiteSpan N = Submodule.span ℂ (AddCircle.fourierLp 2 '' (finiteIndices N : Set ℤ)) :=
  (rfl)

/-- A Fourier character belongs to the finite span exactly when its index is in range. -/
@[simp]
theorem fourierLp_mem_finiteSpan_iff {N : ℕ} {n : ℤ} :
    AddCircle.fourierLp 2 n ∈ finiteSpan N ↔ n ∈ finiteIndices N := by
  refine ⟨?_, fun hn ↦ Submodule.subset_span ⟨n, hn, rfl⟩⟩
  intro h
  by_contra hn
  exact AddCircle.orthonormal_fourier.linearIndependent.notMem_span_image
    (s := (finiteIndices N : Set ℤ)) hn h

/-- The basis of `finiteSpan N` consisting of the characters of weight `|m| ≤ N/2`. -/
def finiteSpanBasis (N : ℕ) : Module.Basis (finiteIndices N) ℂ (finiteSpan N) :=
  have h : LinearIndependent ℂ fun n : (finiteIndices N : Set ℤ) ↦
      AddCircle.fourierLp (T := 2 * π) 2 (n : ℤ) :=
    AddCircle.orthonormal_fourier.linearIndependent.comp _ Subtype.val_injective
  (Module.Basis.span h).map (LinearEquiv.ofEq _ _ (by rw [finiteSpan_def, Set.image_eq_range]))

/-- The basis vector at index `n` is the character `e^{inθ}` in the ambient space. -/
@[simp]
theorem coe_finiteSpanBasis (N : ℕ) (n : finiteIndices N) :
    (finiteSpanBasis N n : Lp ℂ 2 (haarAddCircle (T := 2 * π))) =
      AddCircle.fourierLp 2 (n : ℤ) := by
  simp [finiteSpanBasis]

/-- `finiteSpan N` has dimension `N + 1`. -/
@[simp]
theorem finrank_finiteSpan (N : ℕ) : Module.finrank ℂ (finiteSpan N) = N + 1 := by
  simp [Module.finrank_eq_card_basis (finiteSpanBasis N)]

instance (N : ℕ) : FiniteDimensional ℂ (finiteSpan N) :=
  FiniteDimensional.span_of_finite ℂ ((finiteIndices N).finite_toSet.image _)

/-- A vector lies in the finite span exactly when its Fourier coefficients
`⟪fourierLp 2 n, f⟫` vanish outside `finiteIndices N`. -/
theorem mem_finiteSpan_iff {N : ℕ} {f : Lp ℂ 2 haarAddCircle} :
    f ∈ finiteSpan N ↔ ∀ n ∉ finiteIndices N,
      (AddCircle.fourierBasis (T := 2 * π)).repr f n = 0 := by
  set b := AddCircle.fourierBasis (T := 2 * π)
  constructor
  · intro hf n hn
    rw [b.repr_apply_apply, AddCircle.coe_fourierBasis]
    have h : finiteSpan N ≤ LinearMap.ker (innerSL ℂ (AddCircle.fourierLp 2 n)).toLinearMap :=
      Submodule.span_le.mpr <| Set.image_subset_iff.mpr fun m hm ↦
        AddCircle.orthonormal_fourier.2 (ne_of_mem_of_not_mem hm hn).symm
    exact h hf
  · intro hf
    have hsum : HasSum (fun n ↦ b.repr f n • b n) (∑ n ∈ finiteIndices N, b.repr f n • b n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [hf n hn, zero_smul]
    rw [← hsum.unique (b.hasSum_repr f)]
    exact Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _ <| by
      rw [AddCircle.coe_fourierBasis]
      exact fourierLp_mem_finiteSpan_iff.mpr hn

/-- **Vanishing of matrix elements at degree `N/2`.** For `ℓ = N/2`, `e = N mod 2` and weights
`m = n - e/2`, `m' = n' - e/2`, the matrix element `D_{m'm}(g)` of `principalSeries ℓ e` vanishes
for every `g` when `|m| ≤ ℓ < |m'|`. -/
theorem principalSeries_matrixElement_eq_zero_of_notMem_finiteIndices (N : ℕ) {n' n : ℤ}
    (hn' : n' ∉ finiteIndices N) (hn : n ∈ finiteIndices N) (g : SU11) :
    matrixElement (principalSeries ((N : ℂ) / 2) (Fin.ofNat 2 N))
      (AddCircle.fourierBasis (T := 2 * π)) n' n g = 0 := by
  obtain ⟨α, t, γ, -, -, -, rfl⟩ := exists_euler_eq g
  -- Write the weights as `N/2 + a`, `N/2 + b` with `a = n' - ⌈N/2⌉` and `b = n - ⌈N/2⌉`.
  have h2 : ((((N : ℤ) + 1) / 2 : ℤ) : ℝ) = N / 2 + (N % 2 : ℕ) / 2 := by
    have h := congrArg (Int.cast : ℤ → ℝ)
      (by omega : (((N : ℤ) + 1) / 2) * 2 = N + ((N % 2 : ℕ) : ℤ))
    push_cast [-Int.natCast_emod] at h
    linarith
  have hw (k : ℤ) : (k : ℝ) - (N % 2 : ℕ) / 2 = N / 2 + ((k - ((N : ℤ) + 1) / 2 : ℤ) : ℝ) := by
    push_cast [h2]
    ring
  rw [principalSeries_matrixElement_euler_eq, Fin.val_ofNat, hw, hw,
    boostMatrixElement_eq_zero_of_lt N _ _ t, mul_zero]
  · rw [← hw]
    exact mem_finiteIndices_iff.mp hn
  · rw [← hw]
    exact lt_of_not_ge (mt mem_finiteIndices_iff.mpr hn')

/-- `principalSeries (N/2) (N mod 2)` maps every character `e^{inθ}` with `n ∈ finiteIndices N`
into `finiteSpan N`. -/
theorem principalSeries_fourierLp_mem_finiteSpan (N : ℕ) (g : SU11) {n : ℤ}
    (hn : n ∈ finiteIndices N) :
    principalSeries ((N : ℂ) / 2) (Fin.ofNat 2 N) g (AddCircle.fourierLp 2 n) ∈ finiteSpan N := by
  refine mem_finiteSpan_iff.mpr fun n' hn' ↦ ?_
  simpa only [HilbertBasis.repr_apply_apply, matrixElement_def, AddCircle.coe_fourierBasis] using
    principalSeries_matrixElement_eq_zero_of_notMem_finiteIndices N hn' hn g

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

/-- Identify the finite principal series with the bundled restriction to `finiteSpan N`. -/
theorem finitePrincipalSeries_eq_subrepresentation (N : ℕ) :
    finitePrincipalSeries N =
      (principalSeries ((N : ℂ) / 2) (Fin.ofNat 2 N)).subrepresentation (finiteSpan N)
        (fun g _ ↦ principalSeries_apply_mem_finiteSpan N g) :=
  (rfl)

/-- `finitePrincipalSeries N` acts on `finiteSpan N` by `principalSeries (N/2) (N mod 2)`. -/
@[simp]
theorem coe_finitePrincipalSeries_apply (N : ℕ) (g : SU11) (f : finiteSpan N) :
    (finitePrincipalSeries N g f : Lp ℂ 2 haarAddCircle) =
      principalSeries ((N : ℂ) / 2) (Fin.ofNat 2 N) g f :=
  coe_subrepresentation_apply g f

end TauCeti.SU11
