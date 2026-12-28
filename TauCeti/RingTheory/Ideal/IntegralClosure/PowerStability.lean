/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.IntegralClosure
public import TauCeti.RingTheory.Japanese
public import TauCeti.RingTheory.ReesAlgebra.PowerSeries

import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Stability of the integral closures of the powers of an ideal

Let `I` be an ideal of a Noetherian domain `R`, and write `J‾` for the integral closure of an ideal
`J`. This file gives a finiteness criterion for the existence of `k` with
`(I ^ (n + k))‾ = I ^ n * (I ^ k)‾` for all `n`, so that the closures of the powers of `I` are
determined by finitely many of them and `(I ^ (n + k))‾ ≤ I ^ n`.

The criterion is phrased over the power series Rees algebra `T = Ideal.reesPowerSeries I`, the ring
of power series over `R` whose coefficient of `X ^ n` lies in `I ^ n`. If `c` is integral over
`I ^ n`, then `c X ^ n` is integral over `T`, and over a domain it is a fraction of elements of `T`.
Hence if `T` is N-1, that is, if its integral closure in its fraction field is a finite `T`-module,
these monomials span a finite `T`-module. It is then spanned by finitely many monomials
`c X ^ d` with `c ∈ (I ^ d)‾`, and comparing coefficients gives the equality with `k` the largest
of the exponents `d`.

Over a complete local ring `R` the ring `T` is a complete Noetherian local ring
(`Ideal.isAdicComplete_maximalIdeal_reesPowerSeries`), which is why power series are used in place
of the Rees algebra `R[It]` of polynomials.

## Main results

* `Ideal.isIntegral_reesPowerSeries_monomial`: if `c ∈ (I ^ n)‾`, then `c X ^ n` is integral over
  the power series Rees algebra of `I`.
* `Ideal.exists_integralClosure_pow_add_eq_of_fg_span`: if these monomials span a finitely generated
  module, then `(I ^ (n + k))‾ = I ^ n * (I ^ k)‾` for some `k` and all `n`.
* `Ideal.exists_integralClosure_pow_add_eq_of_isN1`: over a Noetherian domain this holds as soon as
  the power series Rees algebra of `I` is N-1.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Proposition 5.3.4 and its proof.
-/

public section

open PowerSeries

namespace Ideal

variable {R : Type*} [CommRing R] {I : Ideal R}

/-- If `c` is integral over `I ^ n`, then `c X ^ n` is integral over the power series Rees algebra
of `I`. -/
theorem isIntegral_reesPowerSeries_monomial {n : ℕ} {c : R} (hc : c ∈ (I ^ n).integralClosure) :
    IsIntegral I.reesPowerSeries (monomial n c : R⟦X⟧) := by
  rw [mem_integralClosure_pow_iff_isIntegral_monomial] at hc
  let ι : reesAlgebra I →+* I.reesPowerSeries :=
    (Polynomial.coeToPowerSeries.ringHom.comp (reesAlgebra I).val.toRingHom).codRestrict
      I.reesPowerSeries fun f ↦ coe_mem_reesPowerSeries_iff.mpr f.property
  simpa using hc.map_of_comp_eq ι Polynomial.coeToPowerSeries.ringHom (RingHom.ext fun _ ↦ rfl)

/-- If the monomials `c X ^ n` with `c` integral over `I ^ n` span a finitely generated module over
the power series Rees algebra of `I`, then the integral closures of the powers of `I` are eventually
the powers of `I` times a fixed one. -/
theorem exists_integralClosure_pow_add_eq_of_fg_span
    (h : (Submodule.span I.reesPowerSeries
      {f : R⟦X⟧ | ∃ n, ∃ c ∈ (I ^ n).integralClosure, monomial n c = f}).FG) :
    ∃ k : ℕ, ∀ n : ℕ,
      (I ^ (n + k)).integralClosure = I ^ n * (I ^ k).integralClosure := by
  obtain ⟨t, hts, ht⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp h
  have hts' : ∀ f ∈ t, ∃ n, ∃ c ∈ (I ^ n).integralClosure, monomial n c = f := fun _ hf ↦ hts hf
  choose! d c hc hdc using hts'
  refine ⟨t.sup d, fun n ↦ le_antisymm (fun x hx ↦ ?_) ?_⟩
  · have hxt : (monomial (n + t.sup d) x : R⟦X⟧) ∈
        Submodule.span I.reesPowerSeries (t : Set R⟦X⟧) :=
      ht ▸ Submodule.subset_span ⟨_, x, hx, rfl⟩
    obtain ⟨τ, -, hτ⟩ := Submodule.mem_span_finset.mp hxt
    rw [← coeff_monomial_same (n + t.sup d) x, ← hτ, map_sum]
    refine Ideal.sum_mem _ fun f hf ↦ ?_
    have hle : d f ≤ t.sup d := Finset.le_sup hf
    -- With `k = t.sup d`, this coefficient lies in `I ^ (n + (k - d f)) * (I ^ d f)‾`.
    have hcoeff : coeff (n + t.sup d) (τ f • f) =
        coeff (n + (t.sup d - d f)) (τ f : R⟦X⟧) * c f := by
      have h (g : R⟦X⟧) : coeff (n + (t.sup d - d f) + d f) (g * monomial (d f) (c f)) =
          coeff (n + (t.sup d - d f)) g * c f := by
        rw [monomial_eq_C_mul_X_pow, ← mul_assoc, coeff_mul_X_pow, coeff_mul_C]
      rw [Subalgebra.smul_def, smul_eq_mul, ← h, hdc f hf, add_assoc, Nat.sub_add_cancel hle]
    rw [hcoeff]
    have hmul : I ^ (t.sup d - d f) * (I ^ d f).integralClosure ≤
        (I ^ t.sup d).integralClosure := by
      calc _ ≤ (I ^ (t.sup d - d f)).integralClosure * (I ^ d f).integralClosure :=
            mul_mono_left (le_integralClosure _)
        _ ≤ _ := by
          simpa [Nat.sub_add_cancel hle] using
            integralClosure_pow_mul_integralClosure_pow_le I (t.sup d - d f) (d f)
    refine mul_mono_right hmul ?_
    rw [← mul_assoc, ← pow_add]
    exact mul_mem_mul (mem_reesPowerSeries_iff.mp (τ f).property _) (hc f hf)
  · exact (mul_mono_left (le_integralClosure _)).trans
      (integralClosure_pow_mul_integralClosure_pow_le I n _)

/-- Let `I` be an ideal of a Noetherian domain. If the power series Rees algebra of `I` is N-1,
then the integral closures of the powers of `I` are eventually the powers of `I` times a fixed
one. -/
theorem exists_integralClosure_pow_add_eq_of_isN1 [IsDomain R] [IsNoetherianRing R]
    [TauCeti.Ring.IsN1 I.reesPowerSeries] :
    ∃ k : ℕ, ∀ n : ℕ,
      (I ^ (n + k)).integralClosure = I ^ n * (I ^ k).integralClosure := by
  refine exists_integralClosure_pow_add_eq_of_fg_span
    (TauCeti.Ring.IsN1.fg_span_of_forall_isIntegral ?_ ?_)
  · rintro _ ⟨n, c, hc, rfl⟩
    exact isIntegral_reesPowerSeries_monomial hc
  rintro _ ⟨n, c, hc, rfl⟩
  by_cases hI : I ^ n = ⊥
  · -- The integral closure of the zero ideal is zero.
    have hc0 : c = 0 := by
      have := integralClosure_le_radical _ hc
      rwa [hI, ← Ideal.zero_eq_bot, ← nilradical, nilradical_eq_zero, Ideal.zero_eq_bot,
        mem_bot] at this
    exact ⟨1, one_ne_zero, 0, by simp [hc0]⟩
  -- A nonzero `b ∈ I ^ n`, as a constant, carries `c X ^ n` to `b c X ^ n`.
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine ⟨algebraMap R _ b, ?_, ⟨monomial n (b * c),
    monomial_mem_reesPowerSeries_iff.mpr (Ideal.mul_mem_right _ _ hb)⟩, ?_⟩
  · exact fun h ↦ hb0 (by simpa using congr(constantCoeff ($h : R⟦X⟧)))
  · rw [algebraMap_smul, ← map_smul, smul_eq_mul]
    exact Subalgebra.algebraMap_def _

end Ideal

end
