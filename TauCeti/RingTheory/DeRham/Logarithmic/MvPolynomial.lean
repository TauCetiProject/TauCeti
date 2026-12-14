/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Polynomial
public import TauCeti.RingTheory.DeRham.Logarithmic.Basic
import TauCeti.Algebra.MvPolynomial.Division

/-!
# Logarithmic differential forms on affine spaces

This file specializes the normal crossings logarithmic forms theory of
`TauCeti.RingTheory.DeRham.Logarithmic.Basic` to the multivariate polynomial ring
`MvPolynomial ι A` along a product of coordinate hyperplanes `∏ i ∈ s, MvPolynomial.X i`.

## Main definitions and results

* `TauCeti.DeRham.mvPolynomialLogFormsBasis`: the canonical `MvPolynomial ι A`-basis of
  `logForms A (MvPolynomial ι A) T (∏ i ∈ s, MvPolynomial.X i) n`.
* `TauCeti.DeRham.invSelf_X_mem_simplePoleForms_zero`: on `𝔸¹`, `1 / X` has at most a simple
  pole at `0`.
* `TauCeti.DeRham.invSelf_X_notMem_logForms_zero`: on `𝔸¹` over a nontrivial base ring `A`, `1 / X`
  is not a logarithmic `0`-form along `X`.
-/

public section

namespace TauCeti.DeRham

open _root_.KaehlerDifferential _root_.exteriorPower

/-- The canonical `MvPolynomial ι A`-basis of logarithmic `n`-forms along a monomial divisor
`∏ i ∈ s, X i`. -/
noncomputable def mvPolynomialLogFormsBasis {A T ι : Type*} [CommRing A] [CommRing T] [Algebra A T]
    [Algebra (MvPolynomial ι A) T] [IsScalarTower A (MvPolynomial ι A) T]
    (s : Finset ι) [LinearOrder ι]
    [IsLocalization.Away (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial ι A)) T] (n : ℕ) :
    Module.Basis (Set.powersetCard ι n) (MvPolynomial ι A)
      (logForms A (MvPolynomial ι A) T (∏ i ∈ s, MvPolynomial.X i) n) :=
  logFormsBasis T (KaehlerDifferential.mvPolynomialBasis A ι) MvPolynomial.X s
    (fun i ↦ (KaehlerDifferential.mvPolynomialBasis_apply A _ i).symm)
    (fun i _ ↦ (MvPolynomial.isRegular_X (n := i)).mem_nonZeroDivisors)
    (fun i _ _ ↦ (MvPolynomial.X_dvd_prod_X_mul_iff (Finset.notMem_erase i s)).mp) n

/-- Multiplication by the monomial defining the divisor clears the poles of each polynomial
logarithmic basis vector. The remaining factors are those in the divisor outside its index set. -/
theorem prod_smul_coe_mvPolynomialLogFormsBasis {A T ι : Type*} [CommRing A] [CommRing T]
    [Algebra A T] [Algebra (MvPolynomial ι A) T] [IsScalarTower A (MvPolynomial ι A) T]
    (s : Finset ι) [LinearOrder ι]
    [IsLocalization.Away (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial ι A)) T]
    {n : ℕ} (I : Set.powersetCard ι n) :
    (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial ι A)) •
        (mvPolynomialLogFormsBasis (A := A) (T := T) s n I : Forms A T n) =
      pullback (IsScalarTower.toAlgHom A (MvPolynomial ι A) T) n
        ((∏ i ∈ s \ I.val, (MvPolynomial.X i : MvPolynomial ι A)) •
          (KaehlerDifferential.mvPolynomialBasis A ι).exteriorPower n I) := by
  unfold mvPolynomialLogFormsBasis
  exact prod_smul_coe_logFormsBasis _ _ _ _ _ _ I

/-- On `𝔸¹`, the rational function `1 / X` has at most a simple pole at `0`. -/
theorem invSelf_X_mem_simplePoleForms_zero {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]
    [Algebra (MvPolynomial Unit A) T] [IsScalarTower A (MvPolynomial Unit A) T]
    [IsLocalization.Away (MvPolynomial.X () : MvPolynomial Unit A) T] :
    ((IsLocalization.Away.invSelf (S := T) (MvPolynomial.X () : MvPolynomial Unit A)) •
        exteriorPower.ιMulti T 0 Fin.elim0 : Forms A T 0) ∈
      simplePoleForms A (MvPolynomial Unit A) T (MvPolynomial.X ()) 0 := by
  have hpull : pullback (IsScalarTower.toAlgHom A (MvPolynomial Unit A) T) 0
      (exteriorPower.ιMulti (MvPolynomial Unit A) 0 Fin.elim0) =
      exteriorPower.ιMulti T 0 Fin.elim0 :=
    (exteriorPower.zeroEquiv T Ω[T⁄A]).injective (by simp)
  simpa only [hpull] using invSelf_smul_pullback_mem_simplePoleForms (A := A) (T := T)
    (MvPolynomial.X () : MvPolynomial Unit A) 0
    (exteriorPower.ιMulti (MvPolynomial Unit A) 0 Fin.elim0)

/-- On `𝔸¹` over a nontrivial base ring `A`, `1 / X` is not a logarithmic `0`-form along `X`. -/
theorem invSelf_X_notMem_logForms_zero {A T : Type*} [CommRing A] [Nontrivial A] [CommRing T]
    [Algebra A T] [Algebra (MvPolynomial Unit A) T] [IsScalarTower A (MvPolynomial Unit A) T]
    [hloc : IsLocalization.Away (MvPolynomial.X () : MvPolynomial Unit A) T] :
    ((IsLocalization.Away.invSelf (S := T) (MvPolynomial.X () : MvPolynomial Unit A)) •
        exteriorPower.ιMulti T 0 Fin.elim0 : Forms A T 0) ∉
      logForms A (MvPolynomial Unit A) T (MvPolynomial.X ()) 0 := by
  intro hmem
  have hloc' : IsLocalization.Away (∏ i : Unit, (MvPolynomial.X i : MvPolynomial Unit A)) T := by
    simpa only [Finset.univ_unique, Finset.prod_singleton] using hloc
  have hmem' : ((IsLocalization.Away.invSelf (S := T) (MvPolynomial.X () : MvPolynomial Unit A)) •
        exteriorPower.ιMulti T 0 Fin.elim0 : Forms A T 0) ∈
      logForms A (MvPolynomial Unit A) T (∏ i : Unit, MvPolynomial.X i) 0 := by
    simpa only [Finset.univ_unique, Finset.prod_singleton] using hmem
  obtain ⟨ω₀, hω₀⟩ := (mem_logForms_zero_iff (KaehlerDifferential.mvPolynomialBasis A Unit)
    MvPolynomial.X Finset.univ (fun i ↦ (KaehlerDifferential.mvPolynomialBasis_apply A _ i).symm)
    (fun i _ ↦ (MvPolynomial.isRegular_X (n := i)).mem_nonZeroDivisors)
    (fun i _ _ ↦ (MvPolynomial.X_dvd_prod_X_mul_iff (Finset.notMem_erase i Finset.univ)).mp) _).mp
    hmem'
  have heq := congr_arg (exteriorPower.zeroEquiv T Ω[T⁄A]) hω₀
  rw [zeroEquiv_pullback, IsScalarTower.coe_toAlgHom', map_smul, exteriorPower.zeroEquiv_ιMulti,
    smul_eq_mul, mul_one] at heq
  have h0 : exteriorPower.zeroEquiv (MvPolynomial Unit A) Ω[(MvPolynomial Unit A)⁄A] ω₀ *
      MvPolynomial.X () = 1 := by
    apply IsLocalization.injective
      (M := Submonoid.powers (MvPolynomial.X () : MvPolynomial Unit A)) T
      (Submonoid.powers_le.mpr (MvPolynomial.isRegular_X (n := ())).mem_nonZeroDivisors)
    rw [map_mul, map_one, heq, mul_comm, IsLocalization.Away.mul_invSelf]
  exact MvPolynomial.not_isUnit_X () (IsUnit.of_mul_eq_one_right _ h0)

end TauCeti.DeRham
