/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Components of largest dimension along a chain of ideals

Let `P` be a property of prime ideals that passes to smaller primes, such as `f ∉ q` for a fixed
element `f`, which singles out the components of `Spec R` meeting the open set `D(f)`. For an
ideal `I`, the primes `q ⊇ I` with `P q` are the irreducible closed subsets of `V(I) ∩ D(f)`; for
a finitely generated algebra over a field, their largest `dim R ⧸ q` is the dimension of
`V(I) ∩ D(f)`.

This file proves the dimension count at the start of the proof of the zero estimate for
commutative algebraic groups (Philippon, §5; W00, §8.4). Let `I₀, I₁, …, I_N` be ideals, in the
application an increasing chain, such that every prime `q ⊇ I₀` with `P q` has `dim R ⧸ q < N`,
and such that some prime `q ⊇ I_N` satisfies `P q`. Then there are `r < N` and a prime
`p ⊇ I_{r+1}` with `P p` whose dimension is at least that of every prime `q ⊇ Iᵣ` with `P q`
(`Ideal.exists_isPrime_forall_ringKrullDim_quotient_le`). Otherwise every such prime over
`I_{r+1}` would have smaller dimension than some such prime over `Iᵣ`, so the dimensions of the
primes over `Iᵣ` would be smaller than `N - r`, and there would be no prime over `I_N` at all.
Geometrically, for an increasing chain, `V(p)` is an irreducible component of largest dimension of
`V(Iᵣ) ∩ D(f)` which lies in `V(I_{r+1})`. A prime of largest dimension among the primes `q ⊇ I`
with `P q`, when this dimension is finite, is a minimal prime of `I`
(`Ideal.mem_minimalPrimes_of_forall_ringKrullDim_quotient_le`).

## Main results

* `Ideal.mem_minimalPrimes_of_forall_ringKrullDim_quotient_le`: a prime of largest finite
  dimension among the primes `q ⊇ I` with `P q` is a minimal prime of `I`.
* `Ideal.exists_isPrime_forall_ringKrullDim_quotient_le`: along a sequence of ideals, some prime
  `p ⊇ I_{r+1}` with `P p` has dimension at least that of every prime `q ⊇ Iᵣ` with `P q`. For an
  increasing chain of finite dimension, `p` is then a minimal prime of `Iᵣ`, so that `V(I_{r+1})`
  contains a component of `V(Iᵣ)` of largest dimension among the components satisfying `P`.

## References

* P. Philippon, *Lemmes de zéros dans les groupes algébriques commutatifs*, Bull. Soc. Math.
  France 114 (1986), 355–383, §5.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §8.4 (chapter by D. Roy).
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R]

/-- The dimension of the quotient by a prime ideal is not `⊥`. -/
private theorem exists_ringKrullDim_quotient_eq (p : Ideal R) [p.IsPrime] :
    ∃ k : ℕ∞, ringKrullDim (R ⧸ p) = k :=
  (WithBot.ne_bot_iff_exists.mp
    ((WithBot.bot_lt_coe 0).trans_le ringKrullDim_nonneg_of_nontrivial).ne').imp fun _ h ↦ h.symm

/-- A prime ideal `p ⊇ I` with `P p` whose finite dimension is at least that of every prime
`q ⊇ I` with `P q` is a minimal prime of `I`, provided `P` passes to smaller primes. -/
theorem mem_minimalPrimes_of_forall_ringKrullDim_quotient_le {P : Ideal R → Prop}
    (hP : ∀ ⦃q p : Ideal R⦄, q ≤ p → P p → P q) {I p : Ideal R} [p.IsPrime] (hIp : I ≤ p)
    (hPp : P p) (hfin : ringKrullDim (R ⧸ p) ≠ ⊤)
    (hmax : ∀ q : Ideal R, q.IsPrime → P q → I ≤ q → ringKrullDim (R ⧸ q) ≤ ringKrullDim (R ⧸ p)) :
    p ∈ I.minimalPrimes := by
  refine ⟨⟨inferInstance, hIp⟩, fun q ⟨hq, hIq⟩ hqp ↦ ?_⟩
  by_contra hpq
  have hlt := TauCeti.ringKrullDim_quotient_add_one_le_of_lt (lt_of_le_not_ge hqp hpq)
  have hle := hmax q hq (hP hqp hPp) hIq
  obtain ⟨k, hk⟩ := exists_ringKrullDim_quotient_eq p
  rw [hk] at hlt hle hfin
  induction k using ENat.recTopCoe with
  | top => exact hfin rfl
  | coe k =>
    have := hlt.trans hle
    norm_cast at this
    omega

/-- **A common component of largest dimension along a chain of ideals** (Philippon, §5). Let `P`
be a property of prime ideals and `I₀, I₁, …` a sequence of ideals, in the application an
increasing one. Suppose that every prime `q ⊇ I₀` with `P q` has `dim R ⧸ q < N`, and that some
prime `q ⊇ I_N` satisfies `P q`. Then there are `r < N` and a prime `p ⊇ I_{r+1}` with `P p` such
that `dim R ⧸ q ≤ dim R ⧸ p` for every prime `q ⊇ Iᵣ` with `P q`. -/
theorem exists_isPrime_forall_ringKrullDim_quotient_le {P : Ideal R → Prop}
    {I : ℕ → Ideal R} {N : ℕ}
    (h0 : ∀ q : Ideal R, q.IsPrime → P q → I 0 ≤ q → ringKrullDim (R ⧸ q) < N)
    (hN : ∃ q : Ideal R, q.IsPrime ∧ P q ∧ I N ≤ q) :
    ∃ r < N, ∃ p : Ideal R, p.IsPrime ∧ P p ∧ I (r + 1) ≤ p ∧
      ∀ q : Ideal R, q.IsPrime → P q → I r ≤ q → ringKrullDim (R ⧸ q) ≤ ringKrullDim (R ⧸ p) := by
  by_contra! H
  -- Otherwise the dimension drops at every step, so it is less than `N - r` at step `r`.
  have key : ∀ r ≤ N, ∀ q : Ideal R, q.IsPrime → P q → I r ≤ q →
      ringKrullDim (R ⧸ q) + r < N := by
    intro r
    induction r with
    | zero => simpa using h0
    | succ r ih =>
      intro hr p hp hPp hIp
      obtain ⟨q, hq, hPq, hIq, hlt⟩ := H r (by omega) p hp hPp hIp
      have hq' := ih (by omega) q hq hPq hIq
      obtain ⟨k, hk⟩ := exists_ringKrullDim_quotient_eq q
      obtain ⟨l, hl⟩ := exists_ringKrullDim_quotient_eq p
      rw [hk] at hq' hlt
      rw [hl] at hlt ⊢
      induction k using ENat.recTopCoe with
      | top => simp at hq'
      | coe k =>
        induction l using ENat.recTopCoe with
        | top => simp at hlt
        | coe l =>
          norm_cast at hq' hlt ⊢
          omega
  obtain ⟨q, hq, hPq, hIq⟩ := hN
  have := key N le_rfl q hq hPq hIq
  obtain ⟨k, hk⟩ := exists_ringKrullDim_quotient_eq q
  rw [hk] at this
  induction k using ENat.recTopCoe with
  | top => simp at this
  | coe k =>
    norm_cast at this
    omega

end Ideal
