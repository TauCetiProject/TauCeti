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
invariants is factorially closed in `A`, and therefore algebraically closed in `A`. If `A` is only
reduced, the ring of invariants still contains the units of `A` and the image of every field mapping
to `A`.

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
* `TauCeti.ExponentialMap.natDegree_add_of_mem_invariants`,
  `TauCeti.ExponentialMap.natDegree_mul_of_mem_invariants`: the degree does not change on adding an
  invariant, or on multiplying by an invariant that is not a zero divisor.
* `TauCeti.ExponentialMap.isFactoriallyClosed_invariants`: the ring of invariants is factorially
  closed.
* `TauCeti.ExponentialMap.algebraicClosure_le_invariants`: over a domain acting faithfully, every
  element algebraic over the scalars is invariant.
* `TauCeti.ExponentialMap.algebraMap_mem_invariants`: in a reduced ring, every field of scalars
  consists of invariants, so that `TauCeti.ExponentialMap.extendScalars` applies to it.
* `TauCeti.ExponentialMap.eq_trivial_of_field`: a field has no nontrivial exponential map.

## References

* A. J. Crachiola and L. G. Makar-Limanov, *On the rigidity of small domains*, J. Algebra 284
  (2005), 1–12, §2 and Lemma 2.1.
* S. Kuroda, *A generalization of Nakai's theorem on locally finite iterative higher
  derivations*, Osaka J. Math. 54 (2017), 335–341, §2.
-/

public section

open Polynomial nonZeroDivisors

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

@[simp]
theorem natDegree_zero : φ.natDegree 0 = 0 := by
  rw [natDegree_def, map_zero, Polynomial.natDegree_zero]

@[simp]
theorem leadingCoeff_zero : φ.leadingCoeff 0 = 0 := φ.leadingCoeff_eq_zero.mpr rfl

theorem degree_eq_natDegree {a : A} (ha : a ≠ 0) : φ.degree a = φ.natDegree a :=
  Polynomial.degree_eq_natDegree <| (map_ne_zero_iff φ φ.injective).mpr ha

@[simp]
theorem degree_neg (a : A) : φ.degree (-a) = φ.degree a := by
  rw [degree_def, map_neg, Polynomial.degree_neg, degree_def]

@[simp]
theorem natDegree_neg (a : A) : φ.natDegree (-a) = φ.natDegree a := by
  rw [natDegree_def, map_neg, Polynomial.natDegree_neg, natDegree_def]

@[simp]
theorem leadingCoeff_neg (a : A) : φ.leadingCoeff (-a) = -φ.leadingCoeff a := by
  rw [leadingCoeff_def, map_neg, Polynomial.leadingCoeff_neg, leadingCoeff_def]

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

variable {φ} in
/-- Adding an invariant does not change the degree. -/
theorem natDegree_add_of_mem_invariants (a : A) {b : A} (hb : b ∈ φ.invariants) :
    φ.natDegree (a + b) = φ.natDegree a := by
  rw [natDegree_def, map_add, mem_invariants_iff.mp hb, natDegree_add_C, natDegree_def]

variable {φ} in
/-- Adding an invariant to an element that is not invariant does not change the leading
coefficient. -/
theorem leadingCoeff_add_of_mem_invariants {a b : A} (ha : a ∉ φ.invariants)
    (hb : b ∈ φ.invariants) : φ.leadingCoeff (a + b) = φ.leadingCoeff a := by
  rw [← coeff_natDegree, natDegree_add_of_mem_invariants a hb, map_add,
    mem_invariants_iff_coeff.mp hb _ (φ.natDegree_eq_zero_iff.not.mpr ha), add_zero,
    coeff_natDegree]

variable {φ} in
/-- Multiplying by an invariant that is not a zero divisor does not change the degree. -/
theorem natDegree_mul_of_mem_invariants {u : A} (hu : u ∈ φ.invariants) (hu' : u ∈ A⁰) (a : A) :
    φ.natDegree (u * a) = φ.natDegree a := by
  rw [natDegree_def, map_mul, mem_invariants_iff.mp hu, ← smul_eq_C_mul,
    natDegree_smul_of_smul_regular _ (isRegular_iff_mem_nonZeroDivisors.mpr hu').left.isSMulRegular,
    natDegree_def]

variable {φ} in
/-- The leading coefficient is linear over the invariants that are not zero divisors. -/
theorem leadingCoeff_mul_of_mem_invariants {u : A} (hu : u ∈ φ.invariants) (hu' : u ∈ A⁰)
    (a : A) : φ.leadingCoeff (u * a) = u * φ.leadingCoeff a := by
  rw [← coeff_natDegree, natDegree_mul_of_mem_invariants hu hu', coeff_mul_of_mem_invariants hu,
    coeff_natDegree]

/-! ### Extension of scalars -/

section ExtendScalars

variable (S : Type*) [CommSemiring S] [Algebra S A] (h : ∀ s, algebraMap S A s ∈ φ.invariants)

@[simp]
theorem degree_extendScalars (a : A) : (φ.extendScalars S h).degree a = φ.degree a := by
  simp only [degree_def, extendScalars_apply]

@[simp]
theorem natDegree_extendScalars (a : A) : (φ.extendScalars S h).natDegree a = φ.natDegree a := by
  simp only [natDegree_def, extendScalars_apply]

@[simp]
theorem leadingCoeff_extendScalars (a : A) :
    (φ.extendScalars S h).leadingCoeff a = φ.leadingCoeff a := by
  simp only [leadingCoeff_def, extendScalars_apply]

end ExtendScalars

/-! ### Reduced rings -/

section IsReduced

variable [IsReduced A]

/-- In a reduced ring, every unit is invariant. -/
theorem mem_invariants_of_isUnit {u : A} (hu : IsUnit u) : u ∈ φ.invariants :=
  mem_invariants_iff_coeff.mpr fun n hn ↦ by
    rw [coeff_apply]
    exact ((coeff_isUnit_isNilpotent_of_isUnit (hu.map φ)).2 n hn).eq_zero

/-- If `A` is reduced and is an algebra over a field `K`, not necessarily related to `R`, then the
image of `K` consists of invariants; `K` may also be a semifield. Hence every exponential map on `A`
is an exponential map over `K`, namely `φ.extendScalars K φ.algebraMap_mem_invariants`. -/
theorem algebraMap_mem_invariants {K : Type*} [Semifield K] [Algebra K A] (c : K) :
    algebraMap K A c ∈ φ.invariants := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact φ.mem_invariants_of_isUnit (hc.isUnit.map (algebraMap K A))

end IsReduced

/-- **A field has no nontrivial exponential map.** -/
theorem eq_trivial_of_field {R K : Type*} [CommSemiring R] [Field K] [Algebra R K]
    (φ : ExponentialMap R K) : φ = trivial R K :=
  invariants_eq_top_iff.mp <| eq_top_iff.mpr fun c _ ↦ φ.algebraMap_mem_invariants c

/-! ### Rings without zero divisors -/

section NoZeroDivisors

variable [NoZeroDivisors A]

/-- The degree of a product is the sum of the degrees. -/
@[simp]
theorem degree_mul (a b : A) : φ.degree (a * b) = φ.degree a + φ.degree b := by
  simp only [degree_def, map_mul, Polynomial.degree_mul]

@[simp]
theorem degree_pow [Nontrivial A] (a : A) (n : ℕ) : φ.degree (a ^ n) = n • φ.degree a := by
  simp only [degree_def, map_pow, Polynomial.degree_pow]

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

@[simp]
theorem leadingCoeff_pow (a : A) (n : ℕ) : φ.leadingCoeff (a ^ n) = φ.leadingCoeff a ^ n := by
  simp only [leadingCoeff_def, map_pow, Polynomial.leadingCoeff_pow]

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

/-- The invariants of an exponential map on a unique factorisation domain form a unique
factorisation domain. -/
instance uniqueFactorizationMonoid_invariants [UniqueFactorizationMonoid A] :
    UniqueFactorizationMonoid φ.invariants := by
  have h := φ.isFactoriallyClosed_invariants.uniqueFactorizationMonoid
  let e : φ.invariants.toSubring ≃* φ.invariants :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact e.uniqueFactorizationMonoid h

/-- **If `A` has no zero divisors, the ring of invariants is algebraically closed in `A`.** -/
theorem mem_invariants_of_isAlgebraic {a : A} (ha : IsAlgebraic φ.invariants a) :
    a ∈ φ.invariants :=
  φ.isFactoriallyClosed_invariants.mem_of_isAlgebraic ha

/-- **Elements algebraic over the scalars are invariant.** If `A` has no zero divisors and the
domain `R` acts faithfully on `A`, every element of `A` algebraic over `R` is invariant under every
exponential map on `A` over `R`. -/
theorem algebraicClosure_le_invariants [IsDomain R] [FaithfulSMul R A] :
    Subalgebra.algebraicClosure R A ≤ φ.invariants := by
  have hinj : Function.Injective (algebraMap R φ.invariants) := .of_comp (f := algebraMap _ A) <| by
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
    exact FaithfulSMul.algebraMap_injective R A
  exact fun a ha ↦ φ.mem_invariants_of_isAlgebraic <|
    ((Subalgebra.mem_algebraicClosure R A).1 ha).extendScalars hinj

end FactoriallyClosed

end ExponentialMap

end TauCeti
