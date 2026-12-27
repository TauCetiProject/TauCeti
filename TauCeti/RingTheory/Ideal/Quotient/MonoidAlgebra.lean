/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.Quotient.Frobenius

import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Frobenius

/-!
# Relative Frobenius of monoid algebras

Let `A` be a commutative ring, `p` a prime and `π ∈ A` with `π ^ p ∣ p`. For a commutative monoid
`M`, this file compares the relative Frobenius `[x] ↦ [x ^ p]` from `A[M] ⧸ π` to `A[M] ⧸ π ^ p`
(`TauCeti.frobeniusModPow`) with that of `A`: it is injective, respectively surjective, when the
relative Frobenius of `A` and the `p`-th power map of `M` are.

## Main results

* `TauCeti.MonoidAlgebra.frobeniusModPow_injective`: relative Frobenius of `A[M]` is injective when
  relative Frobenius of `A` and the `p`-th power map of `M` are injective.
* `TauCeti.MonoidAlgebra.frobeniusModPow_surjective`: relative Frobenius of `A[M]` is surjective
  when relative Frobenius of `A` and the `p`-th power map of `M` are surjective.

Each statement has an additive form for `AddMonoidAlgebra`, in which the `p`-th power map of the
monoid becomes multiplication by `p`.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Lemma 3.10 and §8.1.
-/

public section

open Ideal

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {A M : Type*} [CommRing A] [CommMonoid M] {π : A}

namespace MonoidAlgebra

open _root_.MonoidAlgebra

/-- If relative Frobenius `A ⧸ π → A ⧸ π ^ p` and the `p`-th power map of the commutative monoid `M`
are injective, then so is relative Frobenius of `A[M]`. -/
@[to_additive (dont_translate := A) _root_.TauCeti.AddMonoidAlgebra.frobeniusModPow_injective
/-- If relative Frobenius `A ⧸ π → A ⧸ π ^ p` and multiplication by `p` on the additive commutative
monoid `M` are injective, then so is relative Frobenius of `A[M]`. -/]
theorem frobeniusModPow_injective {h : π ^ p ∣ (p : A)}
    (hA : Function.Injective (frobeniusModPow p h)) (hM : Function.Injective fun m : M ↦ m ^ p)
    (h' : algebraMap A (MonoidAlgebra A M) π ^ p ∣ (p : MonoidAlgebra A M)) :
    Function.Injective (frobeniusModPow p h') := by
  refine (frobeniusModPow_injective_iff h').mpr fun y hy ↦ algebraMap_dvd_iff.mpr fun m ↦ ?_
  rw [← map_pow, algebraMap_dvd_iff] at hy
  exact (frobeniusModPow_injective_iff h).mp hA _ <| (dvd_sub_right (hy _)).mp <|
    h.trans (natCast_dvd_coeff_pow_sub_pow Fact.out hM y m)

/-- If relative Frobenius `A ⧸ π → A ⧸ π ^ p` and the `p`-th power map of the commutative monoid `M`
are surjective, then so is relative Frobenius of `A[M]`. -/
@[to_additive (dont_translate := A) _root_.TauCeti.AddMonoidAlgebra.frobeniusModPow_surjective
/-- If relative Frobenius `A ⧸ π → A ⧸ π ^ p` and multiplication by `p` on the additive commutative
monoid `M` are surjective, then so is relative Frobenius of `A[M]`. -/]
theorem frobeniusModPow_surjective {h : π ^ p ∣ (p : A)}
    (hA : Function.Surjective (frobeniusModPow p h)) (hM : Function.Surjective fun m : M ↦ m ^ p)
    (h' : algebraMap A (MonoidAlgebra A M) π ^ p ∣ (p : MonoidAlgebra A M)) :
    Function.Surjective (frobeniusModPow p h') := by
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← RingHom.mem_range]
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | single m r =>
    obtain ⟨n, rfl⟩ := hM m
    obtain ⟨s, hs⟩ := (frobeniusModPow_surjective_iff h).mp hA r
    refine ⟨Ideal.Quotient.mk _ (single n s), ?_⟩
    rw [frobeniusModPow_mk, eq_comm, Ideal.Quotient.eq, mem_span_singleton]
    -- Both monomials have the exponent `n ^ p`, so the divisibility is one of coefficients.
    rw [single_pow, ← single_sub, ← map_pow, algebraMap_dvd_iff]
    classical
    intro k
    rw [coeff_single, Finsupp.single_apply]
    split_ifs
    exacts [hs, dvd_zero _]

end MonoidAlgebra

end TauCeti
