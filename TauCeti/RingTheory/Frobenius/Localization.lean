/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Unramified.LocalRing
import TauCeti.RingTheory.Frobenius
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Iterated Frobenius congruences, and localizations at unramified primes

Let `φ : S →ₐ[A] S` be an arithmetic Frobenius at an ideal `Q` (`AlgHom.IsArithFrobAt`), so that
`φ x ≡ x ^ q (mod Q)` with `q = #(A ⧸ Q ∩ A)`. Its `n`-th iterate then acts on `S ⧸ Q` as the
`q ^ n`-th power map (`AlgHom.IsArithFrobAt.mk_pow_apply`). Applied to the local lift
`hφ.localize` of `φ` on `S_Q`, this is a congruence modulo the maximal ideal of `S_Q`. When
`A = ℤ` and `Q` is unramified over the rational prime `p`, the maximal ideal of `S_Q` is generated
by `p`, so the congruence holds modulo `p` and survives any ring map out of `S_Q`.

## Main results

* `AlgHom.IsArithFrobAt.localize_pow_algebraMap`: the iterates of the local lift extend the
  iterates of `φ`.
* `AlgHom.IsArithFrobAt.natCast_dvd_localize_pow_sub_pow`: at a prime of `S` unramified over
  `p`, the `n`-th iterate of the local lift is the `p ^ n`-th power map modulo `p`, after any ring
  map out of `S_Q`.

## References

The divisibility argument is adapted from `New.Data.dvd_letterEmbedding_sub_pow` in
`grh/src/New/UpperBound/Divisibility/MarkOperator.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace AlgHom.IsArithFrobAt

open IsLocalRing

variable {S : Type*} [CommRing S] {Q : Ideal S}

variable [Q.IsPrime]

/-- The local lift of an iterated arithmetic Frobenius agrees with the iterated global
endomorphism on elements of the original ring. -/
theorem localize_pow_algebraMap {A : Type*} [CommRing A] [Algebra A S]
    {φ : S →ₐ[A] S} (hφ : φ.IsArithFrobAt Q) (n : ℕ) (x : S) :
    (hφ.localize ^ n) (algebraMap S (Localization.AtPrime Q) x) =
      algebraMap S (Localization.AtPrime Q) ((φ ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', AlgHom.mul_apply, AlgHom.mul_apply, ih,
      hφ.localize_algebraMap]

/-- Let `Q` be a prime of `S`, essentially of finite type over `ℤ`, that lies over `p` and is
unramified over `ℤ`. Then the `n`-th iterate of the local lift of an arithmetic Frobenius at `Q`
is the `p ^ n`-th power map modulo `p` on `S_Q`, also after any ring map `f` out of `S_Q`. -/
theorem natCast_dvd_localize_pow_sub_pow [Algebra.EssFiniteType ℤ S]
    [Algebra.IsUnramifiedAt ℤ Q] {p : ℕ} [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {φ : S →ₐ[ℤ] S} (hφ : φ.IsArithFrobAt Q) {R : Type*} [CommRing R]
    (f : Localization.AtPrime Q →+* R) (n : ℕ) (x : Localization.AtPrime Q) :
    (p : R) ∣ f ((hφ.localize ^ n) x) - f x ^ p ^ n := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP : P = Q.under ℤ := Q.over_def P
  have : P.IsPrime := hP ▸ Ideal.IsPrime.under ℤ Q
  let := Localization.AtPrime.algebraOfLiesOver P Q
  have : IsScalarTower ℤ (Localization.AtPrime P) (Localization.AtPrime Q) := inferInstance
  have hmax : maximalIdeal (Localization.AtPrime Q) =
      Ideal.span {(p : Localization.AtPrime Q)} := by
    simpa [P, Ideal.map_span] using (Algebra.IsUnramifiedAt.map_eq ℤ P Q).symm
  have hcard : Nat.card (ℤ ⧸ (maximalIdeal (Localization.AtPrime Q)).under ℤ) = p := by
    rw [← Ideal.under_under (B := S), Localization.AtPrime.under_maximalIdeal]
    exact Ideal.natCard_quotient_under_of_liesOver Q
  have hmk : Ideal.Quotient.mk (maximalIdeal _) ((hφ.localize ^ n) x) =
      Ideal.Quotient.mk (maximalIdeal _) (x ^ p ^ n) := by
    rw [map_pow, hφ.isArithFrobAt_localize.mk_pow_apply, hcard]
  have hdiv : (p : Localization.AtPrime Q) ∣ (hφ.localize ^ n) x - x ^ p ^ n := by
    rw [← Ideal.mem_span_singleton, ← hmax]
    exact Ideal.Quotient.eq.mp hmk
  simpa only [map_natCast, map_sub, map_pow] using map_dvd f hdiv

end AlgHom.IsArithFrobAt
