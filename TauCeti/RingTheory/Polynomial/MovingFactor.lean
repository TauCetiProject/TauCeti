/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Separating polynomial factors by scaling roots

Let `u` be a unit of infinite order in a field. Scaling the roots of a nonzero polynomial `Q` by
`u ^ n` moves its nonzero roots away from any given finite set, for all but finitely many
integers `n`. Hence:

* `Polynomial.finite_setOf_not_isCoprime_scaleRoots_zpow`: if `P` does not vanish at zero, then `P`
  and `Q.scaleRoots (u ^ n)` are coprime for all but finitely many `n`.
* `Polynomial.Monic.eq_and_eq_of_mul_scaleRoots_zpow_eq`: the products
  `P * Q.scaleRoots (u ^ n)`, for infinitely many `n`, determine both factors, among monic `P` that
  do not vanish at zero and nonzero `Q`. This holds over every integral domain.

The second statement fails for a unit of finite order: if `u = 1`, the two factors can be exchanged.
It also fails without the conditions on the factors: a constant can be moved from `Q` to a `P` that
is not monic, and `X * 1 = 1 * X.scaleRoots (u ^ n)`.
-/

public section

namespace Polynomial

variable {K : Type*} [Field K]

/-- If `P` does not vanish at zero, then scaling the roots of `Q ≠ 0` by the powers of a unit `u` of
infinite order makes it coprime to `P`, with finitely many exceptions. -/
theorem finite_setOf_not_isCoprime_scaleRoots_zpow {P Q : K[X]} (hP : P.coeff 0 ≠ 0) (hQ : Q ≠ 0)
    {u : Kˣ} (hu : ¬ IsOfFinOrder u) :
    {n : ℤ | ¬ IsCoprime P (Q.scaleRoots ((u ^ n : Kˣ) : K))}.Finite := by
  classical
  let L := AlgebraicClosure K
  have hP₀ : P ≠ 0 := by rintro rfl; simp at hP
  let v : Lˣ := Units.map (algebraMap K L) u
  have hv : Function.Injective fun n : ℤ ↦ v ^ n := by
    refine injective_zpow_iff_not_isOfFinOrder.mpr fun h ↦ hu ?_
    exact (Units.map_injective (algebraMap K L).injective).isOfFinOrder_iff.mp h
  -- An exceptional exponent makes a root of `P` a multiple of a root of `Q`.
  refine Set.Finite.subset (s := ⋃ r ∈ (P.aroots L).toFinset ×ˢ (Q.aroots L).toFinset,
    {n : ℤ | r.1 ≠ 0 ∧ r.1 = r.2 * (v ^ n : Lˣ)}) ?_ fun n hn ↦ ?_
  · refine Set.Finite.biUnion (Finset.finite_toSet _) fun r _ ↦ Set.Subsingleton.finite ?_
    rintro m ⟨hr, hm⟩ n ⟨-, hn⟩
    have hr₂ : r.2 ≠ 0 := fun h ↦ hr (by rw [hm, h, zero_mul])
    exact hv (Units.ext (mul_left_cancel₀ hr₂ (hm.symm.trans hn)))
  · rw [Set.mem_ofPred_eq, isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L] at hn
    push Not at hn
    obtain ⟨x, hxP, hxQ⟩ := hn
    have hx : x ≠ 0 := by
      rintro rfl
      exact hP ((algebraMap K L).injective (by simpa [aeval_def, eval₂_at_zero] using hxP))
    have hxQ' : x ∈ (Q.scaleRoots ((u ^ n : Kˣ) : K)).aroots L :=
      mem_aroots.mpr ⟨scaleRoots_ne_zero hQ _, hxQ⟩
    rw [aroots_scaleRoots Q ((u ^ n).isUnit.map (algebraMap K L)), Multiset.mem_map] at hxQ'
    obtain ⟨y, hy, hyx⟩ := hxQ'
    simp only [Set.mem_iUnion]
    refine ⟨(x, y), ?_, hx, ?_⟩
    · simpa [hP₀, hxP] using hy
    · rw [← map_zpow, Units.coe_map, mul_comm]
      exact hyx.symm

/-- **Separation of a fixed and a moving factor.** Let `u` be a unit of infinite order in an
integral domain, let `P` and `A` be monic polynomials with nonzero constant coefficients, and let
`Q` be a nonzero polynomial. If `P * Q` and `A * B` agree after scaling the roots of `Q` and `B` by
`u ^ n`, for infinitely many integers `n`, then `P = A` and `Q = B`. -/
theorem Monic.eq_and_eq_of_mul_scaleRoots_zpow_eq {R : Type*} [CommRing R] [IsDomain R]
    {P Q A B : R[X]} (hP : P.Monic) (hA : A.Monic) (hP₀ : P.coeff 0 ≠ 0) (hA₀ : A.coeff 0 ≠ 0)
    (hQ : Q ≠ 0) {u : Rˣ} (hu : ¬ IsOfFinOrder u) {M : Set ℤ} (hM : M.Infinite)
    (h : ∀ n ∈ M, P * Q.scaleRoots ((u ^ n : Rˣ) : R) = A * B.scaleRoots ((u ^ n : Rˣ) : R)) :
    P = A ∧ Q = B := by
  have hB : B ≠ 0 := by
    rintro rfl
    obtain ⟨n, hn⟩ := hM.nonempty
    exact mul_ne_zero hP.ne_zero (scaleRoots_ne_zero hQ _) (by simpa using h n hn)
  -- Over the fraction field, `P` is coprime to a scaling of `B`, and `A` to the same one of `Q`.
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  have hcoeff {p : R[X]} (hp : p.coeff 0 ≠ 0) : (p.map f).coeff 0 ≠ 0 := by
    rwa [coeff_map, map_ne_zero_iff f hf]
  have hmap {p : R[X]} (hp : p ≠ 0) : p.map f ≠ 0 := (Polynomial.map_ne_zero_iff hf).mpr hp
  have hscale {p : R[X]} (hp : p ≠ 0) (n : ℤ) : (p.scaleRoots ((u ^ n : Rˣ) : R)).map f =
      (p.map f).scaleRoots ((Units.map (f : R →* FractionRing R) u ^ n : (FractionRing R)ˣ) :
        FractionRing R) := by
    rw [map_scaleRoots _ _ _ ((map_ne_zero_iff f hf).mpr (leadingCoeff_ne_zero.mpr hp)),
      ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]
  have hv : ¬ IsOfFinOrder (Units.map (f : R →* FractionRing R) u) :=
    fun h ↦ hu ((Units.map_injective hf).isOfFinOrder_iff.mp h)
  obtain ⟨n, hnM, hn⟩ := hM.exists_notMem_finite
    ((finite_setOf_not_isCoprime_scaleRoots_zpow (hcoeff hP₀) (hmap hB) hv).union
      (finite_setOf_not_isCoprime_scaleRoots_zpow (hcoeff hA₀) (hmap hQ) hv))
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
  have h' : (P * Q.scaleRoots ((u ^ n : Rˣ) : R)).map f =
      (A * B.scaleRoots ((u ^ n : Rˣ) : R)).map f := by rw [h n hnM]
  rw [Polynomial.map_mul, Polynomial.map_mul, hscale hQ, hscale hB] at h'
  have hPA : P = A := map_injective f hf <| eq_of_monic_of_associated (hP.map f) (hA.map f) <|
    associated_of_dvd_dvd (hn.1.dvd_of_dvd_mul_right (h' ▸ dvd_mul_right _ _))
      (hn.2.dvd_of_dvd_mul_right (h' ▸ dvd_mul_right _ _))
  subst hPA
  exact ⟨rfl, (scaleRootsMulEquiv (u ^ n)).injective
    (by simpa using mul_left_cancel₀ hP.ne_zero (h n hnM))⟩

end Polynomial
