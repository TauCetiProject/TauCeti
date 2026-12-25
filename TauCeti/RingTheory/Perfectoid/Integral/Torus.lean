/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Basic
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Perfectoid.Integral.Basic

import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RingTheory.Perfectoid.Integral.MonoidAlgebra

/-!
# The perfectoid cover of a `p`-completed torus

Let `A` be a commutative ring, for instance the ring of integers `O_C` of a perfectoid field `C`,
and `K` a set of coordinates. The `p`-completed torus algebra `A⟨T_i^{±1}⟩` is the `p`-adic
completion of the Laurent ring `A[ℤ^(K)]`. Adjoining all `p`-power roots of the coordinates replaces
the exponents `ℤ` by `ℤ[1/p]`, and gives `A⟨T_i^{±1/p^∞}⟩`, the `p`-adic completion of
`A[ℤ[1/p]^(K)]`. Here `ℤ[1/p]` is any ring `N` that is a localization of `ℤ` away from `p`. This is
the local model of the toric cover by which the cohomology of a framed smooth formal scheme is
computed.

## Main definitions

* `TauCeti.PadicTorusAlgebra p A K`: the `p`-completed torus algebra `A⟨T_i^{±1}⟩`.
* `TauCeti.RootTorusAlgebra p A K N`: its cover `A⟨T_i^{±1/p^∞}⟩`.
* `TauCeti.RootTorusAlgebra.cover`: the `A`-algebra map from the first to the second.
* `TauCeti.RootTorusAlgebra.root`: the root `T_i^{1/p^n}` in the cover.

## Main results

* `TauCeti.RootTorusAlgebra.root_succ_pow` and `TauCeti.RootTorusAlgebra.cover_X`: if `N` is a
  localization of `ℤ` away from `p`, the elements `root n i` form a compatible system of `p`-power
  roots, and the cover sends the coordinate `T_i` to `root 0 i`.
* `TauCeti.RootTorusAlgebra.cover_injective`: the cover is injective when `N` has characteristic
  zero.
* `TauCeti.RootTorusAlgebra.isIntegralPerfectoid`: if `p` is prime, `A` is integral perfectoid with
  `p` a nonzerodivisor, and `N` is a localization of `ℤ` away from `p`, then `A⟨T_i^{±1/p^∞}⟩` is
  integral perfectoid.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, §8.1 and Definition 9.3.
* The Lean library `formal-math-library/quantum-topology` (Copyright 2026 Anthropic PBC,
  Apache 2.0), `library/Canon/RingTheory/Perfectoid/SmallAlgebra`, treats the same cover. An index
  of its declarations was consulted; no code is taken from it.
-/

public section

open Ideal
open scoped nonZeroDivisors

namespace TauCeti

variable (p : ℕ) (A K N : Type*) [CommRing A] [CommRing N]

/-- The **`p`-completed torus algebra** `A⟨T_i^{±1}⟩`, for `i : K`: the `p`-adic completion of the
Laurent ring over `A`. -/
-- An abbreviation, so that the algebra structures and the functoriality of `AdicCompletion` apply.
abbrev PadicTorusAlgebra : Type _ :=
  AdicCompletion (span {(p : LaurentRing A K)}) (LaurentRing A K)

/-- The **algebra of the root torus** `A⟨T_i^{±1/p^∞}⟩`, for `i : K`: the `p`-adic completion of the
monoid algebra over `A` of the finitely supported families of exponents in `N`, where `N` is a
model of `ℤ[1/p]`. -/
-- An abbreviation, for the same reason as `PadicTorusAlgebra`.
abbrev RootTorusAlgebra : Type _ :=
  AdicCompletion (span {(p : AddMonoidAlgebra A (K →₀ N))}) (AddMonoidAlgebra A (K →₀ N))

namespace RootTorusAlgebra

section Cover

/-- The **toric cover** `A⟨T_i^{±1}⟩ → A⟨T_i^{±1/p^∞}⟩`: the map of `p`-adic completions induced by
the map `ℤ → N` on exponents. -/
noncomputable def cover : PadicTorusAlgebra p A K →ₐ[A] RootTorusAlgebra p A K N :=
  AdicCompletion.mapₐ (AddMonoidAlgebra.mapDomainAlgHom A A
    (Finsupp.mapRange.addMonoidHom (Int.castAddHom N))) (by simp)

/-- The cover is the map of completions induced by `A[ℤ^(K)] → A[N^(K)]`. -/
theorem cover_def : cover p A K N = AdicCompletion.mapₐ (AddMonoidAlgebra.mapDomainAlgHom A A
    (Finsupp.mapRange.addMonoidHom (Int.castAddHom N))) (by simp) :=
  (rfl)

variable {K}

/-- The cover sends a monomial with integral exponents to the same monomial. -/
@[simp]
theorem cover_single (m : K →₀ ℤ) (a : A) :
    cover p A K N (algebraMap (LaurentRing A K) (PadicTorusAlgebra p A K) (.single m a)) =
      algebraMap (AddMonoidAlgebra A (K →₀ N)) (RootTorusAlgebra p A K N)
        (.single (m.mapRange (Int.cast : ℤ → N) Int.cast_zero) a) := by
  rw [cover_def]
  refine (DFunLike.congr_fun (AdicCompletion.mapₐ_comp_algebraMap _ _) _).trans ?_
  simp

variable {p}

/-- The toric cover `A⟨T_i^{±1}⟩ → A⟨T_i^{±1/p^∞}⟩` is injective when `N` has characteristic zero,
as is the case for `N = ℤ[1/p]` with `p ≠ 0`. -/
theorem cover_injective [CharZero N] : Function.Injective (cover p A K N) := by
  have hinj : Function.Injective (Finsupp.mapRange.addMonoidHom (ι := K) (Int.castAddHom N)) :=
    Finsupp.mapRange_injective _ (map_zero _) Int.cast_injective
  rw [cover_def]
  refine AdicCompletion.mapₐ_injective _ _ fun n ↦ quotientMap_injective' fun x hx ↦ ?_
  have hL : (p : LaurentRing A K) ^ n = algebraMap A _ ((p : A) ^ n) := by
    rw [map_pow, map_natCast]
  have hN : (p : AddMonoidAlgebra A (K →₀ N)) ^ n = algebraMap A _ ((p : A) ^ n) := by
    rw [map_pow, map_natCast]
  rw [mem_comap, span_singleton_pow, mem_span_singleton, hN,
    AddMonoidAlgebra.algebraMap_dvd_iff] at hx
  rw [span_singleton_pow, mem_span_singleton, hL, AddMonoidAlgebra.algebraMap_dvd_iff]
  intro m
  have hm := hx (Finsupp.mapRange.addMonoidHom (Int.castAddHom N) m)
  simpa [-Finsupp.mapRange.addMonoidHom_apply,
    Finsupp.mapDomain_apply_of_injective hinj] using hm

end Cover

variable {K} [IsLocalization.Away (p : ℤ) N]

/-- The root `T_i^{1/p^n}` of the `i`-th coordinate in `A⟨T_i^{±1/p^∞}⟩`. -/
noncomputable def root (n : ℕ) (i : K) : RootTorusAlgebra p A K N :=
  algebraMap (AddMonoidAlgebra A (K →₀ N)) (RootTorusAlgebra p A K N)
    (.single (.single i (IsLocalization.Away.invSelf (p : ℤ) ^ n)) 1)

/-- The root `T_i^{1/p^n}` is the image of the monomial with exponent `p⁻ⁿ` in coordinate `i`. -/
theorem root_def (n : ℕ) (i : K) : root p A N n i =
    algebraMap (AddMonoidAlgebra A (K →₀ N)) (RootTorusAlgebra p A K N)
      (.single (.single i (IsLocalization.Away.invSelf (p : ℤ) ^ n)) 1) :=
  (rfl)

/-- The chosen roots are compatible: `(T_i^{1/p^(n+1)})^p = T_i^{1/p^n}`. -/
@[simp]
theorem root_succ_pow (n : ℕ) (i : K) : root p A N (n + 1) i ^ p = root p A N n i := by
  have h : (p : N) * IsLocalization.Away.invSelf (p : ℤ) = 1 := by
    simpa using IsLocalization.Away.mul_invSelf (S := N) (p : ℤ)
  simp only [root_def, ← map_pow, AddMonoidAlgebra.single_pow, one_pow, Finsupp.smul_single,
    nsmul_eq_mul, pow_succ', ← mul_assoc, h, one_mul]

/-- The `p ^ n`-th power of `T_i^{1/p^n}` is `T_i^{1/p^0}`. -/
@[simp]
theorem root_pow (n : ℕ) (i : K) : root p A N n i ^ p ^ n = root p A N 0 i := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, root_succ_pow, ih]

/-- The cover sends the coordinate `T_i` to the zeroth root `T_i^{1/p^0}`. -/
@[simp]
theorem cover_X (i : K) :
    cover p A K N (algebraMap (LaurentRing A K) (PadicTorusAlgebra p A K) (LaurentRing.X i)) =
      root p A N 0 i := by
  simp [LaurentRing.X_def, root_def]

variable {p}

/-- **The toric cover is integral perfectoid.** If `p` is prime, `A` is an integral perfectoid ring
in which `p` is a nonzerodivisor and `N` is a localization of `ℤ` away from `p`, then
`A⟨T_i^{±1/p^∞}⟩` is integral perfectoid. -/
theorem isIntegralPerfectoid [Fact p.Prime] [Perfectoid.IsIntegralPerfectoid p A]
    (hp : (p : A) ∈ A⁰) : Perfectoid.IsIntegralPerfectoid p (RootTorusAlgebra p A K N) := by
  refine .adicCompletion_natCast_addMonoidAlgebra hp ?_
  have hu : IsUnit (p : N) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := N) (p : ℤ)
  simpa only [Nat.cast_smul_eq_nsmul] using hu.smul_bijective (β := K →₀ N)

end RootTorusAlgebra

end TauCeti
