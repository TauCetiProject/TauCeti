/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex, The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended.Map
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import TauCeti.Algebra.MonoidAlgebra.Localization
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Localization of the extended Rees algebra

Inverting the deformation parameter `t⁻¹` of the extended Rees algebra
`R[It,t⁻¹]` gives the Laurent polynomial ring `R[t,t⁻¹]`.
Geometrically, this identifies the complement of the special fibre of the affine
deformation to the normal cone with the trivial family over the multiplicative group.

The extended Rees algebra also commutes with localization of the coefficients. If `S` is the
localization of `R` away from `r` and `J = I S`, the comparison `R[It,t⁻¹] → S[Jt,t⁻¹]` is the
localization away from `r`. This lets one glue the spectra of the extended Rees algebras of the
ideals of sections of an ideal sheaf over the affine opens of a scheme.

## Main declarations

* `Ideal.extendedReesAlgebra.isLocalizationAway_tInv`: inverting `t⁻¹` gives `R[t,t⁻¹]`.
* `Ideal.extendedReesAlgebra.isLocalizationAway_map`: the comparison map is the localization away
  from `r` if `S = R[1/r]` and `J = I S`.

## Source

The localization at the parameter is adapted from `isLocalization_parameter` in
Paul-Lez/GromovWitten,
[Cones/DeformationSpace.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Cones/DeformationSpace.lean) (Apache-2.0).
-/

public section

open LaurentPolynomial

namespace Ideal.extendedReesAlgebra

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- Inverting the parameter of the extended Rees algebra recovers the entire Laurent
polynomial ring. -/
instance isLocalizationAway_tInv : IsLocalization.Away (tInv I) R[T;T⁻¹] := by
  refine IsLocalization.Away.mk (tInv I) ?_ (fun f ↦ ?_) (fun x y h ↦ ?_)
  · simpa only [Subalgebra.algebraMap_def, Algebra.algebraMap_self_apply, coe_tInv] using
      (isUnit_T (R := R) (-1))
  · let n := (trunc f).natDegree + 1
    let g := f * T (-(n : ℤ))
    have hg : g ∈ I.extendedReesAlgebra := by
      apply Ideal.mem_extendedReesAlgebra_iff_forall_natCast.mpr
      intro m
      dsimp only [g]
      rw [coeff_mul_T, sub_neg_eq_add, ← Nat.cast_add, ← coeff_trunc]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [n]; omega)]
      exact zero_mem _
    refine ⟨n, ⟨g, hg⟩, ?_⟩
    simp only [Subalgebra.algebraMap_def, Algebra.algebraMap_self_apply, coe_tInv,
      g, T_pow]
    congr 2
    simp
  · rw [Subalgebra.algebraMap_def, Subalgebra.algebraMap_def,
      Algebra.algebraMap_self_apply, Algebra.algebraMap_self_apply] at h
    exact ⟨0, by simpa using Subtype.ext h⟩

/-! ### Localization of the coefficients -/

section Map

open scoped AlgebraMonoidAlgebra

variable {I} {S : Type*} [CommRing S] [Algebra R S] {J : Ideal S}

/-- An element of `(I S)ⁿ`, multiplied by a power of `r`, comes from `Iⁿ`. -/
private lemma exists_mul_pow_eq (r : R) [IsLocalization.Away r S] (hJ : J = I.map (algebraMap R S))
    {n : ℕ} {x : S} (hx : x ∈ J ^ n) :
    ∃ (k : ℕ) (a : R), a ∈ I ^ n ∧ x * algebraMap R S r ^ k = algebraMap R S a := by
  rw [hJ, ← Ideal.map_pow] at hx
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, h⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers r) S).mp hx
  exact ⟨k, a, a.property, by simpa using h⟩

/-- Elements of the extended Rees algebra of `I` with the same image in that of the localization
agree after multiplication by a power of `r`. -/
private lemma exists_pow_mul_eq_of_map_eq (r : R) [IsLocalization.Away r S]
    (h : I ≤ J.comap (algebraMap R S)) {x y : I.extendedReesAlgebra}
    (hxy : map (algebraMap R S) h x = map (algebraMap R S) h y) :
    ∃ k : ℕ, algebraMap R I.extendedReesAlgebra r ^ k * x = algebraMap R _ r ^ k * y := by
  -- The Laurent polynomials over `S` are the localization of those over `R`.
  have := AddMonoidAlgebra.isLocalization_coefficients R (M := ℤ) (S := S) (Submonoid.powers r)
  have hxy' : algebraMap R[T;T⁻¹] S[T;T⁻¹] x = algebraMap R[T;T⁻¹] S[T;T⁻¹] y := by
    have h' := congrArg Subtype.val hxy
    rwa [coe_map, coe_map] at h'
  obtain ⟨⟨_, _, ⟨k, rfl⟩, rfl⟩, hk⟩ := IsLocalization.exists_of_eq
    (M := Algebra.algebraMapSubmonoid R[T;T⁻¹] (Submonoid.powers r)) hxy'
  refine ⟨k, Subtype.ext ?_⟩
  simpa using hk

/-- **The extended Rees algebra commutes with localization.** If `S` is the localization of `R`
away from `r` and `J = I S`, the comparison `R[It, t⁻¹] → S[Jt, t⁻¹]` is the localization away
from `r`. -/
theorem isLocalizationAway_map (r : R) [IsLocalization.Away r S]
    (hJ : J = I.map (algebraMap R S)) :
    letI := (map (algebraMap R S) (Ideal.map_le_iff_le_comap.mp hJ.ge)).toAlgebra
    IsLocalization.Away (algebraMap R I.extendedReesAlgebra r) J.extendedReesAlgebra := by
  have h : I ≤ J.comap (algebraMap R S) := Ideal.map_le_iff_le_comap.mp hJ.ge
  let := (map (algebraMap R S) h).toAlgebra
  have hr : algebraMap I.extendedReesAlgebra J.extendedReesAlgebra (algebraMap R _ r) =
      algebraMap S _ (algebraMap R S r) := map_algebraMap _ h r
  refine IsLocalization.Away.mk _ ?_ (fun x ↦ ?_) (fun x y hxy ↦ ?_)
  · rw [hr]
    exact (IsLocalization.Away.algebraMap_isUnit r).map _
  · -- Clear the denominators of the finitely many coefficients of `x`, one monomial at a time.
    rw [hr, as_sum_support x]
    induction (x : S[T;T⁻¹]).coeff.support using Finset.induction_on with
    | empty => exact ⟨0, 0, by simp⟩
    | insert n s hn ih =>
      obtain ⟨k, a, ha⟩ := ih
      obtain ⟨l, b, hb, hbx⟩ :=
        exists_mul_pow_eq r hJ (mem_extendedReesAlgebra_iff.mp x.property n)
      refine ⟨k + l, a * algebraMap R _ r ^ l + ⟨C b * T n,
        C_mul_T_mem_extendedReesAlgebra_iff.mpr hb⟩ * algebraMap R _ r ^ k, ?_⟩
      have hb' : (⟨C ((x : S[T;T⁻¹]).coeff n) * T n, C_mul_T_mem_extendedReesAlgebra_iff.mpr
            (mem_extendedReesAlgebra_iff.mp x.property n)⟩ : J.extendedReesAlgebra) *
          algebraMap S _ (algebraMap R S r) ^ l =
          algebraMap I.extendedReesAlgebra J.extendedReesAlgebra
            ⟨C b * T n, C_mul_T_mem_extendedReesAlgebra_iff.mpr hb⟩ := by
        refine Subtype.ext ?_
        rw [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap, ← C_eq_algebraMap,
          ← map_pow, mul_right_comm, ← map_mul, hbx]
        exact ((coe_map _ h _).trans (by
          rw [map_mul, LaurentPolynomial.mapRingHom_C, LaurentPolynomial.mapRingHom_T])).symm
      rw [Finset.sum_insert hn, add_mul, map_add, map_mul, map_mul, map_pow, map_pow, hr, ← ha,
        ← hb']
      ring
  · exact exists_pow_mul_eq_of_map_eq r h hxy

end Map

end Ideal.extendedReesAlgebra
