/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.WordSeries.Inverse
public import TauCeti.RingTheory.WordSeries.LaurentCoeff
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.RingTheory.HahnSeries.Summable
import TauCeti.RingTheory.LaurentSeries.RatFunc

/-!
# The generating series of the powers of a word series

For a series `f` in noncommuting letters over a ring `R` and a central variable `t`, the inverse of
`1 - t f` collects the powers of `f`: its coefficient at a word `w` is the power series
`∑ₙ ⟨fⁿ, w⟩ tⁿ`, where `⟨fⁿ, w⟩` is the coefficient of `fⁿ` at `w`. No condition on the constant
coefficient of `f` is needed, because the constant coefficient of `1 - t f` is a unit of `R⟦t⟧`.
Over a field `K`, the series `1 - t f` and its inverse already have coefficients in the rational
functions `K(t)`, and the same formula holds in the Laurent series `K((t))`.

This computes the coefficients of the powers of a Laurent polynomial `P` in noncommuting variables,
that is, of an element of the group algebra `K[FreeGroup A]`. Such a `P` is the value at
`y_a = x_a⁻¹` of a polynomial `p` in the letters `x_a = inl a` and `y_a = inr a`. For every `u` in
the free group, the coefficient of `u` in the specialization of `(1 - t p)⁻¹` at `y_a = x_a⁻¹` is
defined, and it is the generating series `∑ₙ [u](Pⁿ) tⁿ`. So this generating series is a
coefficient of the specialization of the inverse of a polynomial over `K(t)`.

In the statements, `t` is `PowerSeries.X` or `RatFunc.X`.

## Main results

* `TauCeti.WordSeries.isUnit_one_sub_powerSeriesX_smul`,
  `TauCeti.WordSeries.isUnit_one_sub_ratFuncX_smul`: `1 - t f` is a unit over `R⟦t⟧` and over
  `K(t)`.
* `TauCeti.WordSeries.inverse_one_sub_powerSeriesX_smul`: the inverse of `1 - t f` over `R⟦t⟧`.
* `TauCeti.WordSeries.algebraMap_coeff_inverse_one_sub_ratFuncX_smul`: the coefficients of the
  inverse of `1 - t f` over `K(t)`, read in `K((t))`.
* `TauCeti.WordSeries.hasLaurentCoeff_inverse_one_sub_ratFuncX_smul`,
  `TauCeti.WordSeries.exists_hasLaurentCoeff_inverse_one_sub_ratFuncX_smul`: the generating series
  of the coefficients at `u` of the powers of a Laurent polynomial in noncommuting variables.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Section 6.7, proof of Corollary 6.7.2, p. 210.
* C. Defant, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0). The results of this file are adapted from
  `isUnit_one_sub_X_smul`, `algebraMap_coeff_ringInverse_one_sub_X_smul`,
  `exists_summableFamily_wordsOver_ringInverse_one_sub_X_smul` and
  `exists_mapDomainRingHom_wordToFreeGroup_eq`, in the namespace `EnumerativeCombinatorics`, in
  `EnumerativeCombinatorics/NoncommutativeSeries/LaurentPolynomialPowers.lean`.
-/

public section

open FreeMonoid (toFreeGroup)
open scoped LaurentSeries PowerSeries RatFunc Ring

namespace TauCeti.WordSeries

section Ring

variable {ι R : Type*} [Ring R]

/-- For every word series `f` over `R`, the series `1 - t f` over `R⟦t⟧` is a unit. -/
theorem isUnit_one_sub_powerSeriesX_smul (f : WordSeries ι R) :
    IsUnit (1 - (PowerSeries.X : R⟦X⟧) • map PowerSeries.C f) := by
  rw [isUnit_iff_isUnit_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
  simp [constantCoeff_apply]

/-- For every word series `f` over `R`, the coefficient of `(1 - t f)⁻¹` at a word `w` is the
generating series `∑ₙ ⟨fⁿ, w⟩ tⁿ` of the coefficients at `w` of the powers of `f`. -/
theorem inverse_one_sub_powerSeriesX_smul (f : WordSeries ι R) :
    (1 - (PowerSeries.X : R⟦X⟧) • map PowerSeries.C f)⁻¹ʳ =
      mk fun w => .mk fun n => coeff w (f ^ n) := by
  classical
  have h : (mk fun w => .mk fun n => coeff w (f ^ n)) *
      (1 - (PowerSeries.X : R⟦X⟧) • map PowerSeries.C f) = 1 := by
    ext w n
    rw [mul_sub, mul_one, coeff_sub, coeff_mul, coeff_mk]
    cases n with
    | zero => simp [apply_ite (PowerSeries.coeff 0)]
    | succ n => simp [PowerSeries.X_mul, ← mul_assoc, pow_succ, coeff_mul, apply_ite]
  rw [(Ring.eq_mul_inverse_iff_mul_eq _ _ _ (isUnit_one_sub_powerSeriesX_smul f)).mpr h, one_mul]

end Ring

section Field

variable {ι A K : Type*} [Field K]

/-- Over `K((t))`, the series `1 - t f` comes both from `K(t)` and from `K⟦t⟧`. -/
private theorem map_one_sub_ratFuncX_smul (f : WordSeries ι K) :
    map (algebraMap K⟮X⟯ K⸨X⸩) (1 - (RatFunc.X : K⟮X⟯) • map (algebraMap K K⟮X⟯) f) =
      map (HahnSeries.ofPowerSeries ℤ K) (1 - (PowerSeries.X : K⟦X⟧) • map PowerSeries.C f) := by
  ext1 v
  simp [RatFunc.algebraMap_eq_C]

/-- For every word series `f` over a field `K`, the series `1 - t f` over `K(t)` is a unit. -/
theorem isUnit_one_sub_ratFuncX_smul (f : WordSeries ι K) :
    IsUnit (1 - (RatFunc.X : K⟮X⟯) • map (algebraMap K K⟮X⟯) f) := by
  rw [← isUnit_map_iff (map (algebraMap K⟮X⟯ K⸨X⸩)), map_one_sub_ratFuncX_smul]
  exact (isUnit_one_sub_powerSeriesX_smul f).map _

/-- For every word series `f` over a field `K`, the coefficient of `(1 - t f)⁻¹` at a word `w` is a
rational function in `t`, and its Laurent expansion is the generating series `∑ₙ ⟨fⁿ, w⟩ tⁿ` of the
coefficients at `w` of the powers of `f`. -/
theorem algebraMap_coeff_inverse_one_sub_ratFuncX_smul (f : WordSeries ι K) (w : FreeMonoid ι) :
    algebraMap K⟮X⟯ K⸨X⸩
        (coeff w (1 - (RatFunc.X : K⟮X⟯) • map (algebraMap K K⟮X⟯) f)⁻¹ʳ) =
      (PowerSeries.mk fun n => coeff w (f ^ n) : K⟦X⟧) := by
  rw [← coeff_map, map_ringInverse, map_one_sub_ratFuncX_smul,
    ← (isUnit_one_sub_powerSeriesX_smul f).map_ringInverse, inverse_one_sub_powerSeriesX_smul,
    coeff_map, coeff_mk]

/-- Let `p` be a polynomial over a field `K` in the letters `x_a` and `y_a`, and let `P` be its
image in the group algebra of the free group, where `y_a` becomes the inverse of `x_a`. Then every
coefficient of the specialization of `(1 - t p)⁻¹` at `y_a = x_a⁻¹` is defined, and the one at `u`
is the generating series `∑ₙ [u](Pⁿ) tⁿ`. -/
theorem hasLaurentCoeff_inverse_one_sub_ratFuncX_smul (p : FreeAlgebra K (A ⊕ A))
    (u : FreeGroup A) :
    HasLaurentCoeff
      (1 - (RatFunc.X : K⟮X⟯) •
        ofFreeAlgebra K⟮X⟯ (A ⊕ A) (FreeAlgebra.lift K (FreeAlgebra.ι K⟮X⟯) p))⁻¹ʳ u
      ((PowerSeries.mk fun n => ((MonoidAlgebra.mapDomainAlgHom K K toFreeGroup
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid p)) ^ n).coeff u : K⟦X⟧) : K⸨X⸩) := by
  have hf (n : ℕ) : {w : {w // toFreeGroup w = u} | PowerSeries.coeff n
      (.mk fun n => coeff w.val (ofFreeAlgebra K (A ⊕ A) p ^ n)) ≠ 0}.Finite := by
    have h := mem_range_ofFreeAlgebra_iff.mp ⟨p ^ n, map_pow (ofFreeAlgebra K (A ⊕ A)) p n⟩
    exact (h.preimage Subtype.val_injective.injOn).subset fun w hw => by simpa using hw
  rw [hasLaurentCoeff_iff]
  refine ⟨.ofPowerSeries ℤ _ hf, fun w => ?_, ?_⟩
  · rw [HahnSeries.SummableFamily.ofPowerSeries_apply, ← map_ofFreeAlgebra,
      algebraMap_coeff_inverse_one_sub_ratFuncX_smul]
  · simp only [HahnSeries.SummableFamily.hsum_ofPowerSeries, PowerSeries.coeff_mk, ← map_pow,
      finsum_coeff_ofFreeAlgebra]

/-- For every Laurent polynomial `P` in noncommuting variables over a field `K`, there is a
polynomial `p` in the letters `x_a` and `y_a` such that, for every `u` in the free group, the
coefficient at `u` of the specialization of `(1 - t p)⁻¹` at `y_a = x_a⁻¹` is the generating series
`∑ₙ [u](Pⁿ) tⁿ`. -/
theorem exists_hasLaurentCoeff_inverse_one_sub_ratFuncX_smul (P : MonoidAlgebra K (FreeGroup A)) :
    ∃ p : FreeAlgebra K (A ⊕ A), ∀ u, HasLaurentCoeff
      (1 - (RatFunc.X : K⟮X⟯) •
        ofFreeAlgebra K⟮X⟯ (A ⊕ A) (FreeAlgebra.lift K (FreeAlgebra.ι K⟮X⟯) p))⁻¹ʳ u
      ((PowerSeries.mk fun n => (P ^ n).coeff u : K⟦X⟧) : K⸨X⸩) := by
  obtain ⟨q, rfl⟩ := MonoidAlgebra.mapDomainAlgHom_surjective (k := K) (R := K)
    FreeMonoid.toFreeGroup_surjective P
  refine ⟨FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm q, fun u => ?_⟩
  simpa only [AlgEquiv.apply_symm_apply] using hasLaurentCoeff_inverse_one_sub_ratFuncX_smul
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm q) u

end Field

end TauCeti.WordSeries
