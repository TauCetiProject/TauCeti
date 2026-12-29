/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.TaylorProduct
import TauCeti.NumberTheory.Divisors
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable

/-!
# The graded pieces of the weighted Taylor filtration

Let `P_{R,N} = TauCeti.TaylorProduct.weightIdeal R N` be the weighted Taylor filtration of the
universal Taylor product `∏_{m ≥ 1} A_m(R)⟦u⟧`, where `A_m(R) = R[q]/(Φ_m)`. Its graded piece
`P_{R,N} / P_{R,N+1}` is the quotient of the ideal `P_{R,N}` by its elements that lie in
`P_{R,N+1}`, which is Mathlib's `Submodule.comap (weightIdeal R N).subtype (weightIdeal R (N + 1))`;
it is a module over the Taylor product, and over `R` by restricting scalars.

The coefficient of `u ^ k` in order `m` has weight `m (k + 1)`. For `N ≠ 0` this weight is `N`
exactly when `m` divides `N` and `k = N / m - 1`, by `Nat.mul_add_one_eq_iff`. A collection of
`P_{R,N}` lies in `P_{R,N+1}` exactly when these coefficients of weight `N` vanish, and every family
of them occurs, so reading them off is an `R`-linear equivalence

`P_{R,N} / P_{R,N+1} ≃ ∏_{m ∣ N} A_m(R)`.

As `A_m(R)` is free of rank `φ(m)` and `∑_{m ∣ N} φ(m) = N`, the graded piece has rank `N` over
a nontrivial ring.

## Main definitions

* `TauCeti.TaylorProduct.weightCoeff N`: the coefficients of weight `N`, namely the coefficient
  of `u ^ (N / m - 1)` in each order `m` dividing `N`, as an `R`-linear map.
* `TauCeti.TaylorProduct.gradedEquiv R N`: the Taylor graded equivalence
  `P_{R,N} / P_{R,N+1} ≃ₗ[R] ∏_{m ∣ N} A_m(R)`, for `N ≠ 0`.

## Main results

* `TauCeti.TaylorProduct.weightCoeff_apply`: the definition unfolded.
* `TauCeti.TaylorProduct.mem_weightIdeal_add_one_iff`: a collection of `P_{R,N}` lies in
  `P_{R,N+1}` exactly when its coefficients of weight `N` vanish.
* `TauCeti.TaylorProduct.single_monomial_mem_weightIdeal`: a single monomial of weight at least
  `N` lies in `P_{R,N}`.
* `TauCeti.TaylorProduct.exists_mem_weightIdeal_weightCoeff_eq`,
  `TauCeti.TaylorProduct.weightCoeff_comp_subtype_surjective`: every family of coefficients of
  weight `N` is that of a collection of `P_{R,N}`.
* `TauCeti.TaylorProduct.gradedEquiv_mk`, `TauCeti.TaylorProduct.gradedEquiv_symm_weightCoeff`:
  the equivalence sends the class of a collection to its coefficients of weight `N`.
* `TauCeti.TaylorProduct.finrank_graded`: over a nontrivial ring the graded piece has rank `N`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, (308)–(309), p. 61.
-/

public section

open scoped Nat Polynomial

open Polynomial (cyclotomic)

namespace TauCeti.TaylorProduct

variable {R : Type*} [CommRing R]

/-- The collection whose only nonzero component is the monomial `c u ^ k` in order `m` lies in
`P_{R,N}` when its weight `m (k + 1)` is at least `N`. -/
theorem single_monomial_mem_weightIdeal {N : ℕ} {m : ℕ+} {k : ℕ} (hk : N ≤ (m : ℕ) * (k + 1))
    (c : AdjoinRoot (cyclotomic (m : ℕ) R)) :
    Pi.single m (PowerSeries.monomial k c) ∈ weightIdeal R N := by
  refine PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.2 fun m' j hj ↦ ?_
  rcases eq_or_ne m' m with rfl | hm
  · rw [Pi.single_eq_same, PowerSeries.coeff_monomial, ite_eq_right]
    rintro rfl
    omega
  · rw [Pi.single_eq_of_ne hm, map_zero]

/-- The coefficients of weight `N`: the coefficient of `u ^ (N / m - 1)` in each order `m`
dividing `N`. -/
noncomputable def weightCoeff (N : ℕ) :
    TaylorProduct R →ₗ[R] ∀ m : {m : ℕ+ // (m : ℕ) ∣ N}, AdjoinRoot (cyclotomic (m : ℕ) R) :=
  LinearMap.pi fun m ↦
    ((PowerSeries.coeff (N / m - 1)).restrictScalars R).comp (LinearMap.proj m.val)

/-- The coefficient of weight `N` in order `m` is the coefficient of `u ^ (N / m - 1)`. -/
@[simp]
theorem weightCoeff_apply (N : ℕ) (x : TaylorProduct R) (m : {m : ℕ+ // (m : ℕ) ∣ N}) :
    weightCoeff N x m = PowerSeries.coeff (N / m - 1) (x m) := by
  simp [weightCoeff]

/-- Every family of coefficients of weight `N` is that of a collection of `P_{R,N}`: the one with
the prescribed coefficient of `u ^ (N / m - 1)` in each order `m` dividing `N`, and no other
nonzero coefficient. -/
theorem exists_mem_weightIdeal_weightCoeff_eq {N : ℕ}
    (v : ∀ m : {m : ℕ+ // (m : ℕ) ∣ N}, AdjoinRoot (cyclotomic (m : ℕ) R)) :
    ∃ x ∈ weightIdeal R N, weightCoeff N x = v := by
  classical
  refine ⟨fun m ↦ if h : (m : ℕ) ∣ N then PowerSeries.monomial (N / m - 1) (v ⟨m, h⟩) else 0,
    PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.2 fun m k hk ↦ ?_,
    funext fun m ↦ by simp [m.property]⟩
  split_ifs with hm
  · -- The order-`m` component is a monomial of weight `m (N / m) = N`.
    have hN : N ≤ (m : ℕ) * (N / m - 1 + 1) :=
      (Nat.mul_div_cancel' hm).symm.le.trans (Nat.mul_le_mul_left _ (by omega))
    simpa using PowerSeries.mem_weightIdeal_iff_coeff_eq_zero.1
      (single_monomial_mem_weightIdeal hN (v ⟨m, hm⟩)) m k hk
  · exact map_zero _

/-- Reading off the coefficients of weight `N` maps `P_{R,N}` onto `∏_{m ∣ N} A_m(R)`. -/
theorem weightCoeff_comp_subtype_surjective (N : ℕ) :
    Function.Surjective
      ((weightCoeff (R := R) N).comp ((weightIdeal R N).subtype.restrictScalars R)) := fun v ↦ by
  obtain ⟨x, hx, rfl⟩ := exists_mem_weightIdeal_weightCoeff_eq v
  exact ⟨⟨x, hx⟩, rfl⟩

section NeZero

variable {N : ℕ} [NeZero N]

/-- A collection of `P_{R,N}` lies in `P_{R,N+1}` exactly when its coefficients of weight `N`
vanish. -/
theorem mem_weightIdeal_add_one_iff {x : TaylorProduct R} (hx : x ∈ weightIdeal R N) :
    x ∈ weightIdeal R (N + 1) ↔ weightCoeff N x = 0 := by
  rw [PowerSeries.mem_weightIdeal_iff_coeff_eq_zero] at hx ⊢
  refine ⟨fun h ↦ funext fun m ↦ h _ _ ?_, fun h m k hk ↦ ?_⟩
  · exact ((Nat.mul_add_one_eq_iff (NeZero.ne N)).2 ⟨m.property, rfl⟩).trans_lt N.lt_succ_self
  · rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with hlt | heq
    · exact hx m k hlt
    · obtain ⟨hm, rfl⟩ := (Nat.mul_add_one_eq_iff (NeZero.ne N)).1 heq
      simpa using congrFun h ⟨m, hm⟩

variable (R N) in
/-- **The Taylor graded equivalence.** For `N ≠ 0`, reading off the coefficients of weight `N` is
an `R`-linear equivalence `P_{R,N} / P_{R,N+1} ≃ ∏_{m ∣ N} A_m(R)`: the class of a collection goes
to the coefficients of `u ^ (N / m - 1)` in its orders `m` dividing `N`. -/
noncomputable def gradedEquiv :
    (weightIdeal R N ⧸ Submodule.comap (weightIdeal R N).subtype (weightIdeal R (N + 1))) ≃ₗ[R]
      ∀ m : {m : ℕ+ // (m : ℕ) ∣ N}, AdjoinRoot (cyclotomic (m : ℕ) R) :=
  (Submodule.Quotient.restrictScalarsEquiv R _).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by
      ext x
      simpa using mem_weightIdeal_add_one_iff x.property) ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ (weightCoeff_comp_subtype_surjective N)

/-- The Taylor graded equivalence sends the class of a collection of `P_{R,N}` to its
coefficients of weight `N`. -/
@[simp]
theorem gradedEquiv_mk (x : weightIdeal R N) :
    gradedEquiv R N (Submodule.Quotient.mk x) = weightCoeff N x := by
  simp [gradedEquiv, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The inverse of the Taylor graded equivalence sends the coefficients of weight `N` of a
collection of `P_{R,N}` to its class. -/
@[simp]
theorem gradedEquiv_symm_weightCoeff (x : weightIdeal R N) :
    (gradedEquiv R N).symm (weightCoeff N x) = Submodule.Quotient.mk x := by
  rw [← gradedEquiv_mk, LinearEquiv.symm_apply_apply]

end NeZero

variable (R) in
/-- **The graded pieces have rank `N`.** Over a nontrivial ring, `P_{R,N} / P_{R,N+1}` has rank
`∑_{m ∣ N} φ(m) = N`. -/
theorem finrank_graded [Nontrivial R] (N : ℕ) :
    Module.finrank R
      (weightIdeal R N ⧸ Submodule.comap (weightIdeal R N).subtype (weightIdeal R (N + 1))) =
        N := by
  rcases eq_or_ne N 0 with rfl | hN
  · -- `P_{R,1}` is the whole product, so the graded piece at `0` is zero.
    have h : weightIdeal R 1 = ⊤ := PowerSeries.weightIdeal_one
    rw [zero_add, h, Submodule.comap_top]
    exact Module.finrank_zero_of_subsingleton
  have : NeZero N := ⟨hN⟩
  rw [(gradedEquiv R N).finrank_eq, Module.finrank_pi_fintype]
  simp only [Polynomial.finrank_adjoinRoot_cyclotomic]
  rw [← (pnatDvdEquivDivisors N).symm.sum_comp]
  simp only [coe_pnatDvdEquivDivisors_symm_apply]
  exact (Finset.sum_coe_sort _ _).trans (Nat.sum_totient N)

end TauCeti.TaylorProduct
