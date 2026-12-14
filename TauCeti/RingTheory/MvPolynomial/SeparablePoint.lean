/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Spectrum.Prime.Jacobson

/-!
# Maximal ideals with separable residue field in multivariate polynomial rings

Let `k` be a field and `h : MvPolynomial σ k` a nonzero multivariate polynomial in an arbitrary
family of variables `σ`. Then `h` avoids some maximal ideal `m` of `MvPolynomial σ k` whose
residue field `MvPolynomial σ k ⧸ m` is a finite separable extension of `k`.

Over an infinite field `k`, `h` does not vanish at some `k`-rational point `x : σ → k`, and the
kernel of evaluation at `x` has residue field `k`. Over a finite (hence perfect) field `k`, `h`
involves only finitely many variables, and applying Zariski's lemma to a closed point in the basic
open `D(h)` of that finitely generated polynomial ring yields a maximal ideal whose residue field
is finite and separable over `k`; pulling back along `MvPolynomial.killCompl` gives the desired
maximal ideal of `MvPolynomial σ k`.

## Main results

* `MvPolynomial.exists_isMaximal_notMem_isSeparable`: every nonzero polynomial in
  `MvPolynomial σ k` over a field `k` avoids some maximal ideal whose residue field is a finite
  separable extension of `k`.
-/

public section

namespace MvPolynomial

/-- Every nonzero multivariate polynomial over a field `k` avoids some maximal ideal whose residue
field is a finite separable extension of `k`. -/
theorem exists_isMaximal_notMem_isSeparable {k σ : Type*} [Field k] (h : MvPolynomial σ k)
    (hh : h ≠ 0) :
    ∃ m : Ideal (MvPolynomial σ k), m.IsMaximal ∧ h ∉ m ∧
      Module.Finite k (MvPolynomial σ k ⧸ m) ∧ Algebra.IsSeparable k (MvPolynomial σ k ⧸ m) := by
  cases finite_or_infinite k
  · obtain ⟨n, f, hf, h₀, rfl⟩ := exists_fin_rename h
    have hh₀ : h₀ ≠ 0 := fun e ↦ hh (by rw [e, map_zero])
    have hne :
        (PrimeSpectrum.basicOpen h₀ : Set (PrimeSpectrum (MvPolynomial (Fin n) k))).Nonempty :=
      ⟨⟨⊥, Ideal.isPrime_bot⟩,
        (PrimeSpectrum.mem_basicOpen h₀ ⟨⊥, Ideal.isPrime_bot⟩).mpr (mt Ideal.mem_bot.mp hh₀)⟩
    obtain ⟨M, hM_mem, hM_closed⟩ :=
      PrimeSpectrum.exists_isClosed_singleton_of_isJacobsonRing _
        (PrimeSpectrum.basicOpen h₀).isOpen hne
    have : M.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal M).mp hM_closed
    let := Ideal.Quotient.field M.asIdeal
    have := finite_of_finite_type_of_isJacobsonRing k (MvPolynomial (Fin n) k ⧸ M.asIdeal)
    let φ : MvPolynomial σ k →ₐ[k] MvPolynomial (Fin n) k ⧸ M.asIdeal :=
      (Ideal.Quotient.mkₐ k M.asIdeal).comp (killCompl hf)
    have hsurj : Function.Surjective φ :=
      Ideal.Quotient.mk_surjective.comp fun p ↦ ⟨rename f p, killCompl_rename_app hf p⟩
    let e := Ideal.quotientKerAlgEquivOfSurjective hsurj
    have : Algebra.IsSeparable k (MvPolynomial (Fin n) k ⧸ M.asIdeal) :=
      Algebra.IsAlgebraic.isSeparable_of_perfectField
    exact ⟨RingHom.ker (φ : MvPolynomial σ k →+* MvPolynomial (Fin n) k ⧸ M.asIdeal),
      RingHom.ker_isMaximal_of_surjective _ hsurj,
      mt RingHom.mem_ker.mp (by
        simpa [φ, killCompl_rename_app hf h₀, Ideal.Quotient.eq_zero_iff_mem] using
          (PrimeSpectrum.mem_basicOpen h₀ M).mp (SetLike.mem_coe.mp hM_mem)),
      .equiv e.symm.toLinearEquiv, AlgEquiv.Algebra.isSeparable e.symm⟩
  · obtain ⟨x, hx⟩ : ∃ x, eval x h ≠ 0 :=
      not_forall.mp fun H ↦ hh (funext fun x ↦ by simpa using H x)
    have hsurj : Function.Surjective (aeval (R := k) x) := fun a ↦ ⟨C a, eval_C a⟩
    let e := Ideal.quotientKerAlgEquivOfSurjective hsurj
    exact ⟨RingHom.ker (aeval (R := k) x : MvPolynomial σ k →+* k),
      RingHom.ker_isMaximal_of_surjective _ hsurj,
      mt RingHom.mem_ker.mp hx, .equiv e.symm.toLinearEquiv, AlgEquiv.Algebra.isSeparable e.symm⟩

end MvPolynomial
