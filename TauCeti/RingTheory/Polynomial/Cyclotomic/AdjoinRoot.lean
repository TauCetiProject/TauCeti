/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# The quotient of a polynomial ring by a cyclotomic polynomial

For a commutative ring `R`, the root `z` of the cyclotomic polynomial `Φ_n` in `R[X]/(Φ_n)` is an
`n`-th root of unity, and `R[X]/(Φ_0)` is the zero ring, since `Φ_0 = 1`. Over `ℤ`, `Φ_n` is
irreducible, so it is the minimal polynomial of each of its roots in a domain of characteristic
zero, and realizing `ℤ[X]/(Φ_n)` at such a root is injective. For `n ≠ 0`, `ℤ[X]/(Φ_n)` is a domain
in which `z` is a primitive `n`-th root of unity.

The product `∏_{k = 1}^{n - 1} (1 - z ^ k)` is `n`, over every `R`. Over `ℤ` this is Mathlib's
`IsPrimitiveRoot.prod_one_sub_pow_eq_order`, and the identity passes to `R` along `ℤ → R`. It holds
even where `z` is not a primitive root: over `ZMod 2` at `n = 2`, `z = -1 = 1` has order one, and
the identity `1 - z = 2` reads `0 = 0`.

## Main results

* `Polynomial.aeval_root_cyclotomic`: the root of `Φ_n` in `B[X]/(Φ_n)` is a root of `Φ_n` over
  every ring `A` of which `B` is an algebra. `Polynomial.eval₂_map_root_cyclotomic` is the same for
  its image under a ring homomorphism.
* `Polynomial.eval_root_adjoinRoot_cyclotomic`: the value of `Φ_d` at the root of `Φ_m` in
  `R[X]/(Φ_m)` is the class of `Φ_d`.
* `Polynomial.root_adjoinRoot_cyclotomic_pow_eq_one`,
  `Polynomial.root_adjoinRoot_cyclotomic_pow_mul_eq_one`: the root of `Φ_n` in `R[X]/(Φ_n)` is an
  `n`-th root of unity, hence an `n k`-th root of unity.
* `Polynomial.X_pow_modByMonic_cyclotomic`: the remainder of `X ^ d` modulo `Φ_n` depends only on
  `d` modulo `n`.
* `Polynomial.isUnit_root_adjoinRoot_cyclotomic`: the root of `Φ_n` in `R[X]/(Φ_n)` is a unit.
* `Polynomial.subsingleton_adjoinRoot_cyclotomic_zero`: `R[X]/(Φ_0)` is the zero ring.
* `Polynomial.root_adjoinRoot_cyclotomic_one`: the root of `Φ_1 = X - 1` in `R[X]/(Φ_1)` is `1`.
* `Polynomial.adjoinRootCyclotomicOneEquiv`: evaluation at `1`, as an isomorphism
  `R[X]/(Φ_n) ≃ R` for `n = 1`.
* `Polynomial.lift_adjoinRoot_cyclotomic_injective`: realizing `ℤ[X]/(Φ_n)` at a root of `Φ_n` in
  a domain of characteristic zero is injective.
* `Polynomial.isDomain_adjoinRoot_cyclotomic_int`,
  `Polynomial.isPrimitiveRoot_root_adjoinRoot_cyclotomic_int`: for `n ≠ 0`, `ℤ[X]/(Φ_n)` is a
  domain, and its root of `Φ_n` is a primitive `n`-th root of unity.
* `Polynomial.prod_one_sub_root_adjoinRoot_cyclotomic_pow`: `∏_{k = 1}^{n - 1} (1 - z ^ k) = n`
  in `R[X]/(Φ_n)`. `Polynomial.prod_one_sub_root_adjoinRoot_cyclotomic_pow_mul_add` shifts the
  exponents by a multiple `n j` of `n`.
* `Polynomial.one_sub_root_adjoinRoot_cyclotomic_dvd`: `1 - z` divides `n` in `R[X]/(Φ_n)`, for
  `n ≠ 1`.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The root of `Φ_n` in `B[X]/(Φ_n)`, for an `A`-algebra `B`, is a root of the cyclotomic
polynomial over `A`. -/
theorem aeval_root_cyclotomic (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] (n : ℕ) :
    aeval (AdjoinRoot.root (cyclotomic n B)) (cyclotomic n A) = 0 := by
  rw [← aeval_map_algebraMap B, map_cyclotomic, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

/-- The value of `Φ_d` at the root of `Φ_m` in `R[X]/(Φ_m)` is the class of `Φ_d`. -/
@[simp]
theorem eval_root_adjoinRoot_cyclotomic (d m : ℕ) :
    (cyclotomic d (AdjoinRoot (cyclotomic m R))).eval (AdjoinRoot.root _) =
      AdjoinRoot.mk _ (cyclotomic d R) := by
  rw [← AdjoinRoot.aeval_eq, aeval_def, eval₂_eq_eval_map, map_cyclotomic]

/-- The image of the root of `Φ_n` in `B[X]/(Φ_n)` under a ring homomorphism to `T` is a root of the
cyclotomic polynomial over every ring `A` with a ring homomorphism to `T`. -/
theorem eval₂_map_root_cyclotomic {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
    (g : A →+* T) (φ : AdjoinRoot (cyclotomic n B) →+* T) :
    (cyclotomic n A).eval₂ g (φ (AdjoinRoot.root (cyclotomic n B))) = 0 := by
  rw [eval₂_eq_eval_map, map_cyclotomic, ← map_cyclotomic n (φ.comp (AdjoinRoot.of _)),
    ← eval₂_eq_eval_map, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]

variable (R n) in
/-- The root of `Φ_n` in `R[X]/(Φ_n)` is an `n`-th root of unity. -/
theorem root_adjoinRoot_cyclotomic_pow_eq_one : AdjoinRoot.root (cyclotomic n R) ^ n = 1 := by
  have h := AdjoinRoot.mk_eq_zero.mpr (cyclotomic.dvd_X_pow_sub_one n R)
  rwa [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h

variable (R n) in
/-- The root of `Φ_n` in `R[X]/(Φ_n)` is also an `n k`-th root of unity. -/
theorem root_adjoinRoot_cyclotomic_pow_mul_eq_one (k : ℕ) :
    AdjoinRoot.root (cyclotomic n R) ^ (n * k) = 1 := by
  rw [pow_mul, root_adjoinRoot_cyclotomic_pow_eq_one, one_pow]

/-- The remainder of `X ^ d` modulo `Φ_n` depends only on `d` modulo `n`. -/
theorem X_pow_modByMonic_cyclotomic (R : Type*) [Ring R] (n d : ℕ) :
    X ^ d %ₘ cyclotomic n R = X ^ (d % n) %ₘ cyclotomic n R := by
  have h : (X ^ d : ℤ[X]) %ₘ cyclotomic n ℤ = X ^ (d % n) %ₘ cyclotomic n ℤ := by
    refine modByMonic_eq_of_dvd_sub (cyclotomic.monic n ℤ) (AdjoinRoot.mk_eq_mk.1 ?_)
    rw [map_pow, map_pow, AdjoinRoot.mk_X]
    exact pow_eq_pow_mod d (root_adjoinRoot_cyclotomic_pow_eq_one ℤ n)
  simpa [map_modByMonic _ (cyclotomic.monic n ℤ)] using congrArg (map (Int.castRingHom R)) h

variable (R) in
/-- `R[X]/(Φ_0)` is the zero ring, since `Φ_0 = 1`. -/
theorem subsingleton_adjoinRoot_cyclotomic_zero : Subsingleton (AdjoinRoot (cyclotomic 0 R)) :=
  subsingleton_of_zero_eq_one (by simpa using (AdjoinRoot.mk_self (f := cyclotomic 0 R)).symm)

variable (R n) in
/-- The root of `Φ_n` in `R[X]/(Φ_n)` is a unit. For `n = 0` this holds as the ring is zero. -/
theorem isUnit_root_adjoinRoot_cyclotomic : IsUnit (AdjoinRoot.root (cyclotomic n R)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have := subsingleton_adjoinRoot_cyclotomic_zero R
    exact isUnit_of_subsingleton _
  · exact .of_pow_eq_one (root_adjoinRoot_cyclotomic_pow_eq_one R n) hn

variable (R) in
/-- The root of `Φ_1 = X - 1` in `R[X]/(Φ_1)` is `1`. -/
@[simp]
theorem root_adjoinRoot_cyclotomic_one : AdjoinRoot.root (cyclotomic 1 R) = 1 := by
  rw [← sub_eq_zero, ← AdjoinRoot.mk_X, ← map_one (AdjoinRoot.mk _), ← map_sub,
    AdjoinRoot.mk_eq_zero, cyclotomic_one]

section CyclotomicOne

variable (R) in
/-- Evaluation at `1` is an isomorphism `R[X]/(Φ_1) ≃ R`, as `Φ_1 = X - 1`. The order is a variable
`n` with `n = 1`, so that the isomorphism applies to the order `((1 : ℕ+) : ℕ)`. -/
noncomputable def adjoinRootCyclotomicOneEquiv (hn : n = 1) :
    AdjoinRoot (cyclotomic n R) ≃ₐ[R] R :=
  (quotientSpanAlgEquivAdjoinRoot _).symm.trans <|
    (Ideal.quotientEquivAlgOfEq R (by rw [hn, cyclotomic_one, C_1])).trans
      (quotientSpanXSubCAlgEquiv 1)

@[simp]
theorem adjoinRootCyclotomicOneEquiv_mk (hn : n = 1) (p : R[X]) :
    adjoinRootCyclotomicOneEquiv R hn (AdjoinRoot.mk _ p) = p.eval 1 := by
  simp [adjoinRootCyclotomicOneEquiv]

@[simp]
theorem adjoinRootCyclotomicOneEquiv_root (hn : n = 1) :
    adjoinRootCyclotomicOneEquiv R hn (AdjoinRoot.root _) = 1 := by
  rw [← AdjoinRoot.mk_X, adjoinRootCyclotomicOneEquiv_mk, eval_X]

@[simp]
theorem adjoinRootCyclotomicOneEquiv_of (hn : n = 1) (r : R) :
    adjoinRootCyclotomicOneEquiv R hn (AdjoinRoot.of _ r) = r := by
  rw [← AdjoinRoot.mk_C, adjoinRootCyclotomicOneEquiv_mk, eval_C]

@[simp]
theorem adjoinRootCyclotomicOneEquiv_symm_apply (hn : n = 1) (r : R) :
    (adjoinRootCyclotomicOneEquiv R hn).symm r = AdjoinRoot.of _ r := by
  rw [AlgEquiv.symm_apply_eq, adjoinRootCyclotomicOneEquiv_of]

/-- Evaluation at `1` commutes with a change of coefficients. -/
@[simp]
theorem adjoinRootCyclotomicOneEquiv_map {S : Type*} [CommRing S] (hn : n = 1) (g : R →+* S)
    (h : cyclotomic n S ∣ (cyclotomic n R).map g) (x : AdjoinRoot (cyclotomic n R)) :
    adjoinRootCyclotomicOneEquiv S hn (AdjoinRoot.map g _ _ h x) =
      g (adjoinRootCyclotomicOneEquiv R hn x) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  simp [eval_one_map]

end CyclotomicOne

/-- Realizing `ℤ[X]/(Φ_n)` at a root `μ` of `Φ_n` in a domain of characteristic zero is
injective. -/
theorem lift_adjoinRoot_cyclotomic_injective {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    {μ : K} (h : (cyclotomic n ℤ).eval₂ (Int.castRingHom K) μ = 0) :
    Function.Injective (AdjoinRoot.lift (Int.castRingHom K) μ h) := by
  -- At `n = 0` the hypothesis `h` says `1 = 0`.
  rcases eq_or_ne n 0 with rfl | hn
  · simp at h
  have hroot : aeval μ (cyclotomic n ℤ) = 0 := by rwa [aeval_def, algebraMap_int_eq]
  have hint : IsIntegral ℤ μ := ⟨_, cyclotomic.monic n ℤ, hroot⟩
  -- `Φ_n` is irreducible over `ℤ`, so it is the minimal polynomial of `μ`.
  have hmin : minpoly ℤ μ = cyclotomic n ℤ :=
    eq_of_monic_of_associated (minpoly.monic hint) (cyclotomic.monic n ℤ)
      ((minpoly.irreducible hint).associated_of_dvd (cyclotomic.irreducible (Nat.pos_of_ne_zero hn))
        (minpoly.isIntegrallyClosed_dvd hint hroot))
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using AdjoinRoot.induction_on with | ih g => ?_
  rw [AdjoinRoot.lift_mk] at hx
  rw [AdjoinRoot.mk_eq_zero, ← hmin]
  exact minpoly.isIntegrallyClosed_dvd hint (by rwa [aeval_def, algebraMap_int_eq])

/-- For `n ≠ 0`, `ℤ[X]/(Φ_n)` is a domain, since `Φ_n` is irreducible over `ℤ`. -/
instance isDomain_adjoinRoot_cyclotomic_int [NeZero n] : IsDomain (AdjoinRoot (cyclotomic n ℤ)) :=
  AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible (NeZero.pos n)).prime

/-- For `n ≠ 0`, the root of `Φ_n` in `ℤ[X]/(Φ_n)` is a primitive `n`-th root of unity: it is a
root of `Φ_n` in a domain of characteristic zero. -/
theorem isPrimitiveRoot_root_adjoinRoot_cyclotomic_int [NeZero n] :
    IsPrimitiveRoot (AdjoinRoot.root (cyclotomic n ℤ)) n := by
  have : CharZero (AdjoinRoot (cyclotomic n ℤ)) := charZero_of_injective_algebraMap
    (AdjoinRoot.of.injective_of_degree_ne_zero (degree_cyclotomic_pos n ℤ (NeZero.pos n)).ne')
  rw [← isRoot_cyclotomic_iff, ← map_cyclotomic n (AdjoinRoot.of (cyclotomic n ℤ))]
  exact AdjoinRoot.isRoot_root _

variable (R n) in
/-- The root `z` of `Φ_n` in `R[X]/(Φ_n)` satisfies `∏_{k = 1}^{n - 1} (1 - z ^ k) = n`. At `n = 1`
the product is empty. -/
theorem prod_one_sub_root_adjoinRoot_cyclotomic_pow :
    ∏ k ∈ Finset.range (n - 1), (1 - AdjoinRoot.root (cyclotomic n R) ^ (k + 1)) = n := by
  cases n with
  | zero =>
    have := subsingleton_adjoinRoot_cyclotomic_zero R
    exact Subsingleton.elim _ _
  | succ n =>
    -- Over `ℤ` this is the product formula for a primitive root of unity in a domain.
    have h := congrArg (AdjoinRoot.map (Int.castRingHom R) _ _
      (map_cyclotomic (n + 1) (Int.castRingHom R)).symm.dvd)
      isPrimitiveRoot_root_adjoinRoot_cyclotomic_int.prod_one_sub_pow_eq_order
    simpa [map_prod, AdjoinRoot.map_root] using h

variable (R) in
/-- For `n ≠ 1`, the root `z` of `Φ_n` in `R[X]/(Φ_n)` satisfies `1 - z ∣ n`. -/
theorem one_sub_root_adjoinRoot_cyclotomic_dvd (hn : n ≠ 1) :
    1 - AdjoinRoot.root (cyclotomic n R) ∣ (n : AdjoinRoot (cyclotomic n R)) := by
  obtain rfl | h0 := eq_or_ne n 0
  · simp
  have h := Finset.dvd_prod_of_mem (fun k ↦ 1 - AdjoinRoot.root (cyclotomic n R) ^ (k + 1))
    (Finset.mem_range.2 (by omega : 0 < n - 1))
  rwa [prod_one_sub_root_adjoinRoot_cyclotomic_pow, zero_add, pow_one] at h

variable (R n) in
/-- The root `z` of `Φ_n` in `R[X]/(Φ_n)` satisfies `∏_{i = 1}^{n - 1} (1 - z ^ (n k + i)) = n`,
since `z ^ (n k) = 1`. -/
theorem prod_one_sub_root_adjoinRoot_cyclotomic_pow_mul_add (k : ℕ) :
    ∏ i ∈ Finset.range (n - 1),
      (1 - AdjoinRoot.root (cyclotomic n R) ^ (n * k + (i + 1))) = n := by
  simp_rw [pow_add _ (n * k), root_adjoinRoot_cyclotomic_pow_mul_eq_one, one_mul]
  exact prod_one_sub_root_adjoinRoot_cyclotomic_pow R n

end Polynomial
