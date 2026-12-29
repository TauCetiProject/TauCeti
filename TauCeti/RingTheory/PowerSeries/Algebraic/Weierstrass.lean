/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.Algebraic.Closure
import TauCeti.RingTheory.Polynomial.IsIntegral
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Weierstrass.DistinguishedQuotient

/-!
# Weierstrass preparation over the algebraic power series

Let `K` be a field of any characteristic. The power series in `K⟦t⟧` that are algebraic over `K[t]`
form the subalgebra `Subalgebra.algebraicClosure K[X] K⟦X⟧`. This file proves Weierstrass
preparation for polynomials over this ring, which is not complete: if `Q(s, t)` is a polynomial in
`s` whose coefficients are algebraic series in `t`, and `Q(s, 0) ≠ 0`, then the two factors of `Q`
over `K⟦t⟧` are polynomials in `s` with algebraic coefficients, and they are coprime over the ring
of algebraic series.

## Main results

* `PowerSeries.exists_isDistinguishedAt_mul_eq`: the factorization `Q = g h` with `g` distinguished
  at `(t)`, `h` a unit of `K⟦t⟧⟦s⟧`, and `g` and `h` coprime.

## References

The factorization, with algebraic coefficients, is a step in the proof of
`COMB.PowerSeries.isAlgebraic_diag_of_mul_rescaleInner_eq` in B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>, commit `8341dccc7961c058876b8a833a1184b43e45faef`, Apache
2.0), file `COMB/DFinite/Diagonal.lean`. There the factors are shown to be coprime over `K⟦t⟧`, by
Weierstrass division. Here the resultant shows that they are coprime over the algebraic series.
-/

public section

open scoped Polynomial PowerSeries

namespace PowerSeries

variable {K : Type*} [Field K]

/-- **Weierstrass preparation over the algebraic series.** Let `Q(s, t)` be a polynomial in `s`
whose coefficients are algebraic series in `t`, with `Q(s, 0) ≠ 0`. Then `Q` is a product `g h` of
coprime polynomials in `s` whose coefficients are algebraic series in `t`, such that `g` is
distinguished at `(t)` and `h` is a unit of `K⟦t⟧⟦s⟧`. -/
theorem exists_isDistinguishedAt_mul_eq {Q : (Subalgebra.algebraicClosure K[X] K⟦X⟧)[X]}
    (hQ : ∃ i, constantCoeff (Q.coeff i : K⟦X⟧) ≠ 0) :
    ∃ g h : (Subalgebra.algebraicClosure K[X] K⟦X⟧)[X],
      (g.map (algebraMap _ K⟦X⟧)).IsDistinguishedAt (Ideal.span {X}) ∧
      IsUnit ((h.map (algebraMap _ K⟦X⟧) : K⟦X⟧[X]) : K⟦X⟧⟦X⟧) ∧ g * h = Q ∧ IsCoprime g h := by
  set ι := algebraMap (Subalgebra.algebraicClosure K[X] K⟦X⟧) K⟦X⟧
  have hι : Function.Injective ι := Subtype.val_injective
  have : IsAdicComplete (IsLocalRing.maximalIdeal K⟦X⟧) K⟦X⟧ := by
    rw [maximalIdeal_eq_span_X]; infer_instance
  have hres : map (IsLocalRing.residue K⟦X⟧) (Q.map ι : K⟦X⟧⟦X⟧) ≠ 0 := by
    obtain ⟨i, hi⟩ := hQ
    refine fun h ↦ hi ?_
    simpa [ι, IsLocalRing.residue_eq_zero_iff, maximalIdeal_eq_span_X, Ideal.mem_span_singleton,
      X_dvd_iff] using congrArg (coeff i) h
  obtain ⟨g, h, H⟩ := exists_isWeierstrassFactorization hres
  have hg := H.isDistinguishedAt
  have hdvd : g ∣ Q.map ι := hg.coe_dvd_coe_iff.mp ⟨h, H.eq_mul⟩
  -- The coefficients of `g` are algebraic, so `g` divides `Q` over the algebraic series.
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  obtain ⟨g, rfl, -, hg₀⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := ι)
    ((Polynomial.lifts_iff_coeff_lifts _).mpr fun i ↦
      ⟨⟨_, (hg.monic.isAlgebraic_coeff_of_dvd hQ0 hdvd i).restrictScalars K[X]⟩, rfl⟩) hg.monic
  obtain ⟨h₀, rfl⟩ := (Polynomial.map_dvd_map ι hι hg₀).mp hdvd
  obtain rfl : h = (h₀.map ι : K⟦X⟧[X]) :=
    mul_left_cancel₀ (Polynomial.coe_eq_zero_iff.not.mpr hg.monic.ne_zero) <| by
      rw [← H.eq_mul, Polynomial.map_mul, Polynomial.coe_mul]
  refine ⟨g, h₀, by rwa [← maximalIdeal_eq_span_X], H.isUnit, rfl, ?_⟩
  -- The resultant of `g` and `h` is a unit of `K⟦t⟧`, hence of the ring of algebraic series.
  have hu := hg.isUnit_resultant_of_isUnit_coeff_zero (Q := h₀.map ι)
    (IsAdicComplete.le_jacobson _) (by simpa using H.isUnit.map constantCoeff)
  rw [← Polynomial.isUnit_resultant_iff_isCoprime hg₀]
  refine IsUnit.of_map (Subalgebra.algebraicClosure K[X] K⟦X⟧).val _ ?_
  rwa [Polynomial.natDegree_map_eq_of_injective hι, Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.resultant_map_map] at hu

end PowerSeries
