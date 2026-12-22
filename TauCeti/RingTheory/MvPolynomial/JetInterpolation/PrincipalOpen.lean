/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Ideal.Point
public import TauCeti.RingTheory.MvPolynomial.JetInterpolation.UniversalMinor

/-!
# The principal open set of a selected minor

A configuration `P : ι → σ → k` of points with coordinates in a field `k` is a rational point of
the affine parameter space with coordinates `X (i, j)`. Its prime in the polynomial ring
`k[X_{i j}]` is the evaluation prime `MvPolynomial.pointToPoint`, the kernel of evaluation at the
coordinates `P i j`, and distinct configurations give distinct primes
(`MvPolynomial.pointToPoint_injective`).

A selected minor `Δ = TauCeti.selectedMinor k d cols` of the universal first-jet matrix defines the
principal open set `D(Δ) = PrimeSpectrum.basicOpen Δ` of the parameter space. The prime of `P`
lies in `D(Δ)` exactly when the corresponding maximal minor of the first-jet matrix of `P` does not
vanish (`TauCeti.pointToPoint_mem_basicOpen_selectedMinor_iff`). Every rational point of `D(Δ)` is
therefore a configuration of distinct points which is well poised in degree `d`: values and first
partial derivatives at its points can be prescribed arbitrarily in degree at most `d`.

An integer selected minor maps into `k[X_{i j}]` as the selected minor over `k`
(`TauCeti.map_selectedMinor`). Over a field of characteristic zero, the principal open set of a
nonzero integer selected minor contains the prime of a configuration with natural coordinates at
most `|ι| (|σ| + 1) d` (`TauCeti.exists_pointToPoint_mem_basicOpen_selectedMinor`). This is the
principal-open form of Couveignes' effective double-point interpolation; it takes a nonzero
selected minor as input.

## Main results

* `TauCeti.pointToPoint_mem_basicOpen_selectedMinor_iff`: the prime of a configuration lies in the
  principal open set of a selected minor iff the corresponding minor of its first-jet matrix does
  not vanish.
* `TauCeti.injective_of_pointToPoint_mem_basicOpen_selectedMinor`,
  `TauCeti.wellPoised_of_pointToPoint_mem_basicOpen_selectedMinor`: every rational point of that
  principal open set is a configuration of distinct, well-poised points.
* `TauCeti.exists_pointToPoint_mem_basicOpen_selectedMinor`: over a field of characteristic zero,
  the principal open set of a nonzero integer selected minor has a rational point with natural
  coordinates at most `|ι| (|σ| + 1) d`.

## References

* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), no. 2, 487–497, §3.
-/

public section

namespace TauCeti

open MvPolynomial

variable {ι σ k : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Field k]
  {d : ℕ} {cols : ι × Option σ → {s : σ →₀ ℕ // s.degree ≤ d}}

/-- The prime of a configuration `P` lies in the principal open set of the selected minor in the
columns `cols` exactly when the corresponding maximal minor of the first-jet matrix of `P` does not
vanish. -/
theorem pointToPoint_mem_basicOpen_selectedMinor_iff {P : ι → σ → k} :
    pointToPoint (k := k) (fun z : ι × σ ↦ P z.1 z.2) ∈
        PrimeSpectrum.basicOpen (selectedMinor k d cols) ↔
      ((firstJetMatrix P d).submatrix id cols).det ≠ 0 := by
  rw [pointToPoint_mem_basicOpen, aeval_selectedMinor]

/-- A configuration whose prime lies in the principal open set of a selected minor consists of
distinct points. -/
theorem injective_of_pointToPoint_mem_basicOpen_selectedMinor {P : ι → σ → k}
    (h : pointToPoint (k := k) (fun z : ι × σ ↦ P z.1 z.2) ∈
      PrimeSpectrum.basicOpen (selectedMinor k d cols)) :
    Function.Injective P :=
  injective_of_det_submatrix_firstJetMatrix_ne_zero
    (pointToPoint_mem_basicOpen_selectedMinor_iff.mp h)

/-- A configuration whose prime lies in the principal open set of a selected minor in degree `d` is
well poised in degree `d`. -/
theorem wellPoised_of_pointToPoint_mem_basicOpen_selectedMinor {P : ι → σ → k}
    (h : pointToPoint (k := k) (fun z : ι × σ ↦ P z.1 z.2) ∈
      PrimeSpectrum.basicOpen (selectedMinor k d cols)) :
    WellPoised P d :=
  wellPoised_of_isUnit_det_submatrix_firstJetMatrix
    (isUnit_iff_ne_zero.mpr (pointToPoint_mem_basicOpen_selectedMinor_iff.mp h))

/-- **Principal-open full-jet locus.** Over a field `k` of characteristic zero, the principal open
set in `Spec k[X_{i j}]` of a nonzero integer selected minor in degree `d`, mapped into
`k[X_{i j}]`, contains the prime of a configuration with natural coordinates at most
`|ι| (|σ| + 1) d`. In particular it is nonempty, and each of its rational points is a configuration
of distinct points which is well poised in degree `d`
(`TauCeti.injective_of_pointToPoint_mem_basicOpen_selectedMinor`,
`TauCeti.wellPoised_of_pointToPoint_mem_basicOpen_selectedMinor`). -/
theorem exists_pointToPoint_mem_basicOpen_selectedMinor [CharZero k]
    (hΔ : selectedMinor ℤ d cols ≠ 0) :
    ∃ P : ι → σ → ℕ, (∀ i j, P i j ≤ Fintype.card ι * (Fintype.card σ + 1) * d) ∧
      pointToPoint (k := k) (fun z : ι × σ ↦ (P z.1 z.2 : k)) ∈
        PrimeSpectrum.basicOpen
          (MvPolynomial.map (Int.castRingHom k) (selectedMinor ℤ d cols)) := by
  obtain ⟨P, hP, hne, -, -⟩ := exists_bounded_wellPoised_of_selectedMinor_ne_zero (k := k) hΔ
  refine ⟨P, hP, ?_⟩
  rw [map_selectedMinor, pointToPoint_mem_basicOpen_selectedMinor_iff (P := fun i j ↦ (P i j : k))]
  rw [eval_selectedMinor] at hne
  have hk := (map_ne_zero_iff (Int.castRingHom k) Int.cast_injective).mpr hne
  rw [(Int.castRingHom k).map_det_submatrix, firstJetMatrix_map] at hk
  simpa using hk

end TauCeti
