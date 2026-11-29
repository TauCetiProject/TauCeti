/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing

/-!
# Specialization of the free monic polynomial

Mathlib's `Polynomial.freeMonic R n` is the universal monic polynomial of formal degree `n` over
`MvPolynomial (Fin n) R`. This module characterizes its specialization to any monic polynomial `p`
of `natDegree` `n` over a commutative semiring (`Polynomial.map_freeMonic_eq_iff`) and over an
`R`-algebra `S` (`Polynomial.map_algHom_freeMonic_eq_iff`, `Polynomial.map_aeval_coeff_freeMonic`).

## Main results

* `Polynomial.map_freeMonic_eq_iff`: a ring homomorphism `MvPolynomial (Fin n) R →+* S`
  specializes `Polynomial.freeMonic R n` to a monic polynomial `p` of `natDegree` `n` if and only
  if it maps `MvPolynomial.X i` to `p.coeff i` for each `i : Fin n`.
* `Polynomial.map_algHom_freeMonic_eq_iff`: an `R`-algebra homomorphism
  `MvPolynomial (Fin n) R →ₐ[R] S` specializes `Polynomial.freeMonic R n` to `p` if and only if
  it equals `MvPolynomial.aeval fun i ↦ p.coeff i`.
* `Polynomial.map_aeval_coeff_freeMonic`: `Polynomial.freeMonic R n` specializes to every monic
  polynomial `p` of `natDegree` `n` at `cᵢ = p.coeff i`.
-/

public section

namespace Polynomial

/-- **Characteristic specialization property of `Polynomial.freeMonic`.** For any monic
polynomial `p : S[X]` of `natDegree` `n`, a ring homomorphism `φ : MvPolynomial (Fin n) R →+* S`
realizes `p` from `freeMonic R n` if and only if it sends each variable `X i` to `p.coeff i`. -/
theorem map_freeMonic_eq_iff {R S : Type*} [CommRing R] [CommSemiring S]
    {n : ℕ} {p : S[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (φ : MvPolynomial (Fin n) R →+* S) :
    (freeMonic R n).map φ = p ↔ ∀ i : Fin n, φ (MvPolynomial.X i) = p.coeff i := by
  constructor
  · intro h i
    have hc := congrArg (fun q : S[X] ↦ q.coeff i) h
    simpa [coeff_map, coeff_freeMonic, i.isLt] using hc
  · intro hφ
    ext i
    rw [coeff_map, coeff_freeMonic]
    split_ifs with hi hin
    · exact hφ ⟨i, hi⟩
    · rw [map_one, hin, ← hdeg, hp.coeff_natDegree]
    · rw [map_zero, eq_comm]
      exact coeff_eq_zero_of_natDegree_lt (by lia)

/-- **Unique `R`-algebra specialization of `Polynomial.freeMonic`.** For any monic polynomial
`p : S[X]` of `natDegree` `n` over an `R`-algebra `S`, an `R`-algebra homomorphism
`φ : MvPolynomial (Fin n) R →ₐ[R] S` maps `freeMonic R n` to `p` if and only if
`φ = MvPolynomial.aeval fun i : Fin n ↦ p.coeff i`. -/
theorem map_algHom_freeMonic_eq_iff (R : Type*) [CommRing R] {S : Type*} [CommSemiring S]
    [Algebra R S] {n : ℕ} {p : S[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (φ : MvPolynomial (Fin n) R →ₐ[R] S) :
    (freeMonic R n).map φ.toRingHom = p ↔
      φ = MvPolynomial.aeval (R := R) fun i : Fin n ↦ p.coeff i := by
  rw [map_freeMonic_eq_iff hp hdeg]
  exact ⟨fun h ↦ MvPolynomial.algHom_ext fun i ↦ by simpa using h i,
    fun h i ↦ by simp [h]⟩

/-- The free monic polynomial of formal degree `n` specializes to every monic polynomial `p` of
`natDegree` `n`, at `cᵢ = p.coeff i`. -/
theorem map_aeval_coeff_freeMonic {R S : Type*} [CommRing R] [CommSemiring S] [Algebra R S]
    {n : ℕ} {p : S[X]} (hp : p.Monic) (hdeg : p.natDegree = n) :
    (freeMonic R n).map (MvPolynomial.aeval fun i : Fin n ↦ p.coeff i).toRingHom = p :=
  (map_algHom_freeMonic_eq_iff R hp hdeg _).mpr rfl

end Polynomial
