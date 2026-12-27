/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended.Map
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import TauCeti.Algebra.Polynomial.Laurent.Basic

/-!
# The extended Rees algebra of a localization

Let `R → S` be the localization of a commutative ring away from `r`, and let `I` be an ideal of
`R`. The extended Rees algebra of the extended ideal `I S` is the localization of the extended Rees
algebra of `I` away from `r`. This lets one glue the spectra of the extended Rees algebras of the
ideals of sections of an ideal sheaf over the affine opens of a scheme.

## Main declarations

* `Ideal.extendedReesAlgebra.isLocalizationAway_map`: the comparison
  `R[It, t⁻¹] → S[(IS)t, t⁻¹]` is the localization away from `r`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Chapter 5.
-/

public section

open LaurentPolynomial

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {I : Ideal R} {J : Ideal S}

namespace extendedReesAlgebra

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
  -- The coefficients of `x - y` are killed by powers of `r`; take the largest one.
  have hc (n : ℤ) : algebraMap R S ((x : R[T;T⁻¹]).coeff n) =
      algebraMap R S ((y : R[T;T⁻¹]).coeff n) := by
    have := congrArg (fun z : J.extendedReesAlgebra ↦ (z : S[T;T⁻¹]).coeff n) hxy
    simpa using this
  have hex (n : ℤ) :
      ∃ k : ℕ, r ^ k * (x : R[T;T⁻¹]).coeff n = r ^ k * (y : R[T;T⁻¹]).coeff n := by
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      IsLocalization.exists_of_eq (M := Submonoid.powers r) (hc n)
    exact ⟨k, hk⟩
  choose k hk using hex
  let s := (x : R[T;T⁻¹]).coeff.support ∪ (y : R[T;T⁻¹]).coeff.support
  refine ⟨s.sup k, Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_))⟩
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap,
    ← map_pow, ← Algebra.smul_def, ← Algebra.smul_def, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_smul, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul]
  by_cases hn : n ∈ s
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := k) hn)
    rw [hm, add_comm, pow_add, mul_assoc, mul_assoc, hk]
  · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hn
    rw [hn.1, hn.2]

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

end extendedReesAlgebra

end Ideal
