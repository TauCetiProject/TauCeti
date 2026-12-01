/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Vieta

/-!
# Universal factorization rings and specialization of the free monic polynomial

Composing a point of `Polynomial.UniversalCoprimeFactorizationRing` with values in `R` with the
reduction `R → R ⧸ I` reduces both factors modulo `I`
(`Polynomial.UniversalCoprimeFactorizationRing.homEquiv_mkₐ_comp_fst` and
`Polynomial.UniversalCoprimeFactorizationRing.homEquiv_mkₐ_comp_snd`).

For `Polynomial.freeMonic`, `Polynomial.coeff_freeMonic_fin` gives the in-range coefficients as
variables, `Polynomial.map_aeval_coeff_freeMonic` records its specialization to any monic
polynomial of the matching `natDegree`, and `MvPolynomial.map_vietaAlgHom_freeMonic` specializes it
along `MvPolynomial.vietaAlgHom` to `∏ j, (X - C (X j))`.
-/

public section

open Polynomial

namespace Polynomial

/-- The `i`-th coefficient of `Polynomial.freeMonic R n` is `MvPolynomial.X i`. -/
@[simp]
theorem coeff_freeMonic_fin {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    (freeMonic R n).coeff i = MvPolynomial.X i := by
  rw [coeff_freeMonic, dite_eq_left i.isLt]

/-- **Universal specialization of `Polynomial.freeMonic`.** The free monic polynomial of formal
degree `n` specializes to every monic polynomial `p` of `natDegree` `n` over a commutative
`R`-algebra `S`, at `cᵢ = p.coeff i`. -/
theorem map_aeval_coeff_freeMonic {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} {p : S[X]} (hp : p.Monic) (hdeg : p.natDegree = n) :
    (freeMonic R n).map (MvPolynomial.aeval fun i : Fin n ↦ p.coeff i).toRingHom = p :=
  congrArg Subtype.val ((MvPolynomial.mapEquivMonic R S n).apply_symm_apply (.mk p hp hdeg))

end Polynomial

namespace MvPolynomial

/-- Mapping `Polynomial.freeMonic R m` along `MvPolynomial.vietaAlgHom` factors it into linear
root factors `∏ j, (Polynomial.X - Polynomial.C (X j))`. -/
theorem map_vietaAlgHom_freeMonic (R : Type*) [CommRing R] (m : ℕ) :
    (Polynomial.freeMonic R m).map (vietaAlgHom R m).toRingHom =
      ∏ j : Fin m, (Polynomial.X - Polynomial.C (X j : MvPolynomial (Fin m) R)) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  let P : Polynomial (MvPolynomial (Fin m) R) :=
    ∏ j : Fin m, (Polynomial.X - Polynomial.C (X j))
  have hmon : P.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun j _ ↦ Polynomial.monic_X_sub_C _
  have hdeg : P.natDegree = m := by
    simp [P, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  have hv_eq : vietaAlgHom R m = aeval (fun k : Fin m ↦ P.coeff k) := by
    refine algHom_ext fun k : Fin m ↦ ?_
    rw [aeval_X, vietaAlgHom_X]
  rw [hv_eq]
  exact Polynomial.map_aeval_coeff_freeMonic hmon hdeg

end MvPolynomial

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
