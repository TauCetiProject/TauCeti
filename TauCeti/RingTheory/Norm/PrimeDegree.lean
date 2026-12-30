/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
import TauCeti.Algebra.Ring.Action.PrimeOrder
import TauCeti.FieldTheory.Galois.Trace
import TauCeti.RingTheory.LocalRing.Pointwise

/-!
# The norm of `1 + x` in a Galois extension of rings of prime degree

Let `B/A` be a free extension of domains with a Galois group `G` of prime order `ℓ`, and let `B` be
local with maximal ideal `𝔪`. Expanding the norm `N(1 + x) = ∏_g (1 + g x)` of an `x ∈ 𝔪 ^ m` gives
the sum, over the subsets of `G`, of products of conjugates of `x`. Because `G` has prime order, it
permutes the subsets with at least two elements, other than the whole group, freely, so these terms
collect into the trace of an element `y` of `𝔪 ^ (2 m)`, and

`N(1 + x) = 1 + Tr(x) + Tr(y) + N(x)`.

This is the shape in which the norm is computed on the filtration of the units of `B` by the
subgroups `1 + 𝔪 ^ n`.

## Main results

* `IsGaloisGroup.exists_norm_one_add_eq`: the expansion above.

## References

* J.-P. Serre, *Local Fields*, Chapter V, §3, Lemma 5.
-/

public section

open IsLocalRing

/-- **The norm of `1 + x` in a Galois extension of prime degree** (Serre, *Local Fields*, V §3,
Lemma 5). If a free extension `B/A` of domains has a Galois group of prime order, `B` is local, and
`x` lies in the `m`th power of the maximal ideal of `B`, then there is `y` in its `2 m`th power with
`N(1 + x) = 1 + Tr(x) + Tr(y) + N(x)`. -/
theorem IsGaloisGroup.exists_norm_one_add_eq (A : Type*) {B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] [IsLocalRing B] [Algebra A B] [Module.Free A B] (G : Type*) [Group G]
    [MulSemiringAction G B] [IsGaloisGroup G A B] (hG : (Nat.card G).Prime) {m : ℕ} {x : B}
    (hx : x ∈ maximalIdeal B ^ m) :
    ∃ y ∈ maximalIdeal B ^ (2 * m), Algebra.norm A (1 + x) =
      1 + Algebra.trace A B x + Algebra.trace A B y + Algebra.norm A x := by
  have : Finite G := Nat.finite_of_card_ne_zero hG.ne_zero
  have := Fintype.ofFinite G
  obtain ⟨y, hy, h⟩ :=
    TauCeti.MulSemiringAction.exists_prod_one_add_smul_eq_of_prime_card G hG x
  refine ⟨y, ?_, ?_⟩
  · -- The orbit of `x` lies in `𝔪 ^ m`, so the square of the ideal it spans lies in `𝔪 ^ (2 m)`.
    rw [mul_comm, pow_mul]
    refine Ideal.pow_right_mono (Ideal.span_le.2 ?_) 2 hy
    rintro _ ⟨g, rfl⟩
    exact (TauCeti.IsLocalRing.smul_mem_maximalIdeal_pow_iff g).2 hx
  · -- Read the identity in `B`, where norm and trace are the product and sum of the conjugates.
    apply FaithfulSMul.algebraMap_injective A B
    simpa only [map_add, map_one, algebraMap_norm_eq_prod G, algebraMap_trace_eq_sum G, smul_add,
      smul_one] using h
