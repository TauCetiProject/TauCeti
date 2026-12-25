/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ExponentialMap.Invariants
public import TauCeti.RingTheory.Subring.FactoriallyClosed

/-!
# The degree function of an exponential map

An exponential map `φ : A → A[t]` gives each `a : A` a degree, the degree in `t` of `φ a`. The
invariants are the elements of degree at most `0`, the component `Dₙ` lowers the degree by at least
`n`, and hence the leading coefficient of `φ a` is invariant. If `A` has no zero divisors then the
degree is additive on products, so a factor of a nonzero invariant is invariant: the ring of
invariants is factorially closed in `A`. It therefore contains the units of `A` and the image of
every field mapping to `A`, and it is algebraically closed in `A`.

## Main definitions

* `TauCeti.ExponentialMap.degree`, `TauCeti.ExponentialMap.natDegree`: the degree of `φ a`, with
  values in `WithBot ℕ` and in `ℕ`.
* `TauCeti.ExponentialMap.leadingCoeff`: the leading coefficient of `φ a`.

## Main results

* `TauCeti.ExponentialMap.degree_mul`, `TauCeti.ExponentialMap.degree_add_le`,
  `TauCeti.ExponentialMap.degree_add_eq_max`, `TauCeti.ExponentialMap.degree_eq_bot`: `φ.degree`
  is a degree function.
* `TauCeti.ExponentialMap.degree_le_zero_iff`: the invariants are the elements of degree at most
  `0`.
* `TauCeti.ExponentialMap.degree_coeff_add_le`: `deg (Dₙ a) + n ≤ deg a`.
* `TauCeti.ExponentialMap.leadingCoeff_mem_invariants`: leading coefficients are invariant.
* `TauCeti.ExponentialMap.isFactoriallyClosed_invariants`: the ring of invariants is factorially
  closed.
* `TauCeti.ExponentialMap.algebraMap_mem_invariants`: every field of scalars consists of
  invariants, so that `TauCeti.ExponentialMap.extendScalars` applies to it.
* `TauCeti.ExponentialMap.eq_trivial_of_field`: a field has no nontrivial exponential map.

## References

* A. J. Crachiola and L. G. Makar-Limanov, *On the rigidity of small domains*, J. Algebra 284
  (2005), 1–12, §2 and Lemma 2.1.
* S. Kuroda, *A generalization of Nakai's theorem on locally finite iterative higher
  derivations*, Osaka J. Math. 54 (2017), 335–341, §2.
-/

public section

open Polynomial

namespace TauCeti

namespace ExponentialMap

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] (φ : ExponentialMap R A)

/-- The **degree** of `a` with respect to an exponential map `φ`: the degree of the polynomial
`φ a`. It is `⊥` exactly when `a = 0`. -/
noncomputable def degree (a : A) : WithBot ℕ := (φ a).degree

/-- The degree of `a` with respect to an exponential map `φ` as a natural number: the
`Polynomial.natDegree` of `φ a`, which is `0` for `a = 0`. -/
noncomputable def natDegree (a : A) : ℕ := (φ a).natDegree

/-- The **leading coefficient** of `a` with respect to an exponential map `φ`: the leading
coefficient of the polynomial `φ a`. -/
noncomputable def leadingCoeff (a : A) : A := (φ a).leadingCoeff

theorem degree_def (a : A) : φ.degree a = (φ a).degree := (rfl)

theorem natDegree_def (a : A) : φ.natDegree a = (φ a).natDegree := (rfl)

theorem leadingCoeff_def (a : A) : φ.leadingCoeff a = (φ a).leadingCoeff := (rfl)

/-- The leading coefficient of `a` is `Dₙ a` for `n` the degree of `a`. -/
theorem coeff_natDegree (a : A) : φ.coeff (φ.natDegree a) a = φ.leadingCoeff a :=
  φ.coeff_apply _ a

@[simp]
theorem degree_eq_bot {a : A} : φ.degree a = ⊥ ↔ a = 0 := by
  rw [degree_def, Polynomial.degree_eq_bot, map_eq_zero_iff φ φ.injective]

@[simp]
theorem leadingCoeff_eq_zero {a : A} : φ.leadingCoeff a = 0 ↔ a = 0 := by
  rw [leadingCoeff_def, Polynomial.leadingCoeff_eq_zero, map_eq_zero_iff φ φ.injective]

@[simp]
theorem degree_zero : φ.degree 0 = ⊥ := φ.degree_eq_bot.mpr rfl

theorem degree_eq_natDegree {a : A} (ha : a ≠ 0) : φ.degree a = φ.natDegree a :=
  Polynomial.degree_eq_natDegree <| (map_ne_zero_iff φ φ.injective).mpr ha

@[simp]
theorem degree_neg (a : A) : φ.degree (-a) = φ.degree a := by
  rw [degree_def, map_neg, Polynomial.degree_neg, degree_def]

theorem degree_add_le (a b : A) : φ.degree (a + b) ≤ max (φ.degree a) (φ.degree b) := by
  simpa only [degree_def, map_add] using Polynomial.degree_add_le (φ a) (φ b)

/-- The degree of a sum of two elements of different degrees is the larger degree. -/
theorem degree_add_eq_max {a b : A} (h : φ.degree a ≠ φ.degree b) :
    φ.degree (a + b) = max (φ.degree a) (φ.degree b) := by
  simp only [degree_def, map_add] at h ⊢
  rcases h.lt_or_gt with h | h
  · rw [degree_add_eq_right_of_degree_lt h, max_eq_right h.le]
  · rw [degree_add_eq_left_of_degree_lt h, max_eq_left h.le]

/-! ### Degree and invariants -/

/-- The invariants are the elements of `natDegree` zero. -/
@[simp]
theorem natDegree_eq_zero_iff {a : A} : φ.natDegree a = 0 ↔ a ∈ φ.invariants := by
  rw [natDegree_def, mem_invariants_iff, Polynomial.natDegree_eq_zero_iff_degree_le_zero,
    Polynomial.degree_le_zero_iff, coeff_apply_zero]

/-- The invariants are the elements of degree at most `0`. -/
@[simp]
theorem degree_le_zero_iff {a : A} : φ.degree a ≤ 0 ↔ a ∈ φ.invariants := by
  rw [← natDegree_eq_zero_iff, natDegree_def, Polynomial.natDegree_eq_zero_iff_degree_le_zero,
    degree_def]

variable {φ} in
/-- An invariant element is its own leading coefficient. -/
theorem leadingCoeff_of_mem_invariants {a : A} (ha : a ∈ φ.invariants) :
    φ.leadingCoeff a = a := by
  rw [← coeff_natDegree, φ.natDegree_eq_zero_iff.mpr ha, coeff_zero_apply]

/-- The component `Dₙ` lowers `natDegree` by at least `n`, in truncated subtraction. -/
theorem natDegree_coeff_le (n : ℕ) (a : A) :
    φ.natDegree (φ.coeff n a) ≤ φ.natDegree a - n := by
  rw [natDegree_def, apply_coeff]
  exact natDegree_hasseDeriv_le (φ a) n

/-- **The component `Dₙ` lowers the degree by at least `n`.** -/
theorem degree_coeff_add_le (n : ℕ) (a : A) : φ.degree (φ.coeff n a) + n ≤ φ.degree a := by
  by_cases h : φ.coeff n a = 0
  · simp [h]
  have ha : a ≠ 0 := fun ha ↦ h (by rw [ha, map_zero])
  have hn : n ≤ φ.natDegree a := le_natDegree_of_ne_zero (φ.coeff_apply n a ▸ h)
  rw [φ.degree_eq_natDegree h, φ.degree_eq_natDegree ha]
  exact_mod_cast (Nat.add_le_add_right (φ.natDegree_coeff_le n a) n).trans_eq
    (Nat.sub_add_cancel hn)

/-- **The leading coefficient of every element is invariant.** -/
@[simp]
theorem leadingCoeff_mem_invariants (a : A) : φ.leadingCoeff a ∈ φ.invariants := by
  rw [← natDegree_eq_zero_iff, ← coeff_natDegree]
  simpa using φ.natDegree_coeff_le (φ.natDegree a) a

/-! ### Rings without zero divisors -/

section NoZeroDivisors

variable [NoZeroDivisors A]

/-- The degree of a product is the sum of the degrees. -/
@[simp]
theorem degree_mul (a b : A) : φ.degree (a * b) = φ.degree a + φ.degree b := by
  simp only [degree_def, map_mul, Polynomial.degree_mul]

theorem natDegree_mul {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) :
    φ.natDegree (a * b) = φ.natDegree a + φ.natDegree b := by
  simp only [natDegree_def, map_mul]
  exact Polynomial.natDegree_mul ((map_ne_zero_iff φ φ.injective).mpr ha)
    ((map_ne_zero_iff φ φ.injective).mpr hb)

@[simp]
theorem natDegree_pow (a : A) (n : ℕ) : φ.natDegree (a ^ n) = n * φ.natDegree a := by
  simp only [natDegree_def, map_pow, Polynomial.natDegree_pow]

@[simp]
theorem leadingCoeff_mul (a b : A) :
    φ.leadingCoeff (a * b) = φ.leadingCoeff a * φ.leadingCoeff b := by
  simp only [leadingCoeff_def, map_mul, Polynomial.leadingCoeff_mul]

end NoZeroDivisors

/-! ### Factorial closedness -/

section FactoriallyClosed

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [NoZeroDivisors A]
  (φ : ExponentialMap R A)

/-- **The ring of invariants of an exponential map on a ring without zero divisors is factorially
closed**: a factor of a nonzero invariant is invariant. -/
theorem isFactoriallyClosed_invariants : φ.invariants.toSubring.IsFactoriallyClosed :=
  Subring.isFactoriallyClosed_of_mem_iff_le_zero φ.natDegree
    (fun _ _ hab hb ↦ natDegree_le_of_dvd (map_dvd φ hab) ((map_ne_zero_iff φ φ.injective).mpr hb))
    fun _ ↦ by rw [Subalgebra.mem_toSubring, Nat.le_zero, natDegree_eq_zero_iff]

/-- Every unit is invariant. -/
theorem mem_invariants_of_isUnit {u : A} (hu : IsUnit u) : u ∈ φ.invariants :=
  φ.isFactoriallyClosed_invariants.mem_of_isUnit hu

/-- **The ring of invariants is algebraically closed in `A`.** -/
theorem mem_invariants_of_isAlgebraic {a : A} (ha : IsAlgebraic φ.invariants a) :
    a ∈ φ.invariants :=
  φ.isFactoriallyClosed_invariants.mem_of_isAlgebraic ha

/-- If `A` is an algebra over a field `K`, not necessarily related to `R`, then the image of `K`
consists of invariants. Hence every exponential map on `A` is an exponential map over `K`, namely
`φ.extendScalars K φ.algebraMap_mem_invariants`. -/
theorem algebraMap_mem_invariants {K : Type*} [Field K] [Algebra K A] (c : K) :
    algebraMap K A c ∈ φ.invariants :=
  φ.isFactoriallyClosed_invariants.map_mem (algebraMap K A) c

end FactoriallyClosed

/-- **A field has no nontrivial exponential map.** -/
theorem eq_trivial_of_field {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (φ : ExponentialMap R K) : φ = trivial R K :=
  invariants_eq_top_iff.mp <| eq_top_iff.mpr fun c _ ↦ φ.algebraMap_mem_invariants c

end ExponentialMap

end TauCeti
