/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing

/-!
# Universal factorization rings and specialization of the free monic polynomial

Composing a point of `Polynomial.UniversalCoprimeFactorizationRing` with values in `R` with the
reduction `R → R ⧸ I` reduces both factors modulo `I`
(`Polynomial.UniversalCoprimeFactorizationRing.homEquiv_mkₐ_comp_fst` and
`Polynomial.UniversalCoprimeFactorizationRing.homEquiv_mkₐ_comp_snd`).

For `Polynomial.freeMonic`, `Polynomial.coeff_freeMonic_fin` gives the in-range coefficients as
variables, `Polynomial.map_algHom_freeMonic_eq_iff` characterizes the unique specializing
`R`-algebra homomorphism to any monic polynomial of the matching `natDegree`, and
`Polynomial.map_aeval_coeff_freeMonic` records that specialization.
-/

public section

open Polynomial

namespace Polynomial

/-- The `i`-th coefficient of `Polynomial.freeMonic R n` is `MvPolynomial.X i`. -/
@[simp]
theorem coeff_freeMonic_fin {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    (freeMonic R n).coeff i = MvPolynomial.X i := by
  rw [coeff_freeMonic, dite_eq_left i.isLt]

/-- **Unique `R`-algebra specialization of `Polynomial.freeMonic`.** For any monic polynomial
`p : S[X]` of `natDegree` `n` over a commutative `R`-algebra `S`, an `R`-algebra homomorphism
`φ : MvPolynomial (Fin n) R →ₐ[R] S` maps `freeMonic R n` to `p` if and only if
`φ = MvPolynomial.aeval fun i : Fin n ↦ p.coeff i`. -/
theorem map_algHom_freeMonic_eq_iff {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} {p : S[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (φ : MvPolynomial (Fin n) R →ₐ[R] S) :
    (freeMonic R n).map φ.toRingHom = p ↔
      φ = MvPolynomial.aeval fun i : Fin n ↦ p.coeff i := by
  refine ⟨fun h ↦ MvPolynomial.algHom_ext fun i ↦ ?_, fun h ↦ ?_⟩
  · rw [MvPolynomial.aeval_X, ← h, coeff_map, coeff_freeMonic_fin]
    rfl
  · subst h
    ext i
    rw [coeff_map, coeff_freeMonic]
    split_ifs with hi hin
    · simp
    · rw [hin, ← hdeg, hp.coeff_natDegree, map_one]
    · rw [map_zero, coeff_eq_zero_of_natDegree_lt]
      omega

/-- **Universal specialization of `Polynomial.freeMonic`.** The free monic polynomial of formal
degree `n` specializes to every monic polynomial `p` of `natDegree` `n` over a commutative
`R`-algebra `S`, at `cᵢ = p.coeff i`. -/
theorem map_aeval_coeff_freeMonic {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} {p : S[X]} (hp : p.Monic) (hdeg : p.natDegree = n) :
    (freeMonic R n).map (MvPolynomial.aeval fun i : Fin n ↦ p.coeff i).toRingHom = p :=
  (map_algHom_freeMonic_eq_iff hp hdeg _).mpr rfl

end Polynomial

namespace Polynomial.UniversalCoprimeFactorizationRing

variable {R : Type*} [CommRing R] (I : Ideal R) {n : ℕ} (m k : ℕ) (hn : n = m + k)
  (P : MonicDegreeEq R n) (φ : UniversalCoprimeFactorizationRing m k hn P →ₐ[R] R)

/-- Composing a point of the universal coprime factorization ring with values in `R` with the
reduction `R → R ⧸ I` reduces its first factor modulo `I`. -/
lemma homEquiv_mkₐ_comp_fst :
    (homEquiv (R ⧸ I) m k hn P ((Ideal.Quotient.mkₐ R I).comp φ)).val.1.val =
      (homEquiv R m k hn P φ).val.1.val.map (Ideal.Quotient.mk I) := by
  rw [homEquiv_comp_fst, ← AlgHom.toRingHom_eq_coe, Ideal.Quotient.mkₐ_toRingHom]
  simp

/-- Composing a point of the universal coprime factorization ring with values in `R` with the
reduction `R → R ⧸ I` reduces its second factor modulo `I`. -/
lemma homEquiv_mkₐ_comp_snd :
    (homEquiv (R ⧸ I) m k hn P ((Ideal.Quotient.mkₐ R I).comp φ)).val.2.val =
      (homEquiv R m k hn P φ).val.2.val.map (Ideal.Quotient.mk I) := by
  rw [homEquiv_comp_snd, ← AlgHom.toRingHom_eq_coe, Ideal.Quotient.mkₐ_toRingHom]
  simp

end Polynomial.UniversalCoprimeFactorizationRing
