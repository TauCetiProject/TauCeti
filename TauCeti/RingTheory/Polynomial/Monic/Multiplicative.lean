/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.RingTheory.Polynomial.Monic.Divisors
public import TauCeti.RingTheory.Polynomial.Monic.Factorization
import TauCeti.Data.Finsupp.Interval

/-!
# Multiplicative functions of a monic polynomial given by local factors

Let `K` be a domain whose polynomial ring has unique factorization, such as a field or `ℤ`. A
family `c f k`, for `f` a monic irreducible polynomial over `K` and `k` a natural number, with
`c f 0 = 1`, defines the function `p ↦ ∏_f c f (v_f(p))` on monic polynomials, where `v_f(p)` is the
multiplicity of `f` in `p`. It is multiplicative on coprime pairs, but not on all pairs: the
completely multiplicative functions are the case `c f k = (c f 1) ^ k`, treated in
`TauCeti.NumberTheory.LSeries.MonicPolynomial`.

This file proves that **divisor sums are local**: the sum over the monic divisors `r` of `p` is
`∑_{r ∣ p} ∏_f c f (v_f(r)) = ∏_f ∑_{j ≤ v_f(p)} c f j`. The Euler product of such a function over a
finite field is `TauCeti.Polynomial.hasProd_expand_monicIrreducible`, in
`TauCeti.RingTheory.Polynomial.Monic.EulerProduct`.

## Main results

* `TauCeti.Polynomial.finprod_multiplicity_finsupp_prod_pow`: `∏_f c f (v_f(p))` as a finite
  product, and `TauCeti.Polynomial.hasFiniteMulSupport_multiplicity`: its finite support.
* `Polynomial.Monic.finprod_pow_natDegree_mul_multiplicity`:
  `∏_f a ^ (deg f * v_f(p)) = a ^ deg p`.
* `TauCeti.Polynomial.sum_monic_dvd_finprod_multiplicity`: divisor sums are local.
-/

public section

open Finset

namespace TauCeti.Polynomial

open _root_.Polynomial

variable {K : Type*} [CommRing K] [IsDomain K]

section CommMonoid

variable {M : Type*} [CommMonoid M]

/-- Only finitely many local factors `c f (v_f(p))` of a polynomial `p` differ from `1`, when
`c f 0 = 1` for all `f`. This includes `p = 0`, where `multiplicity f 0 = 0` by convention. -/
theorem hasFiniteMulSupport_multiplicity {c : MonicIrreducible K → ℕ → M}
    (hc : ∀ f, c f 0 = 1) (p : K[X]) :
    Function.HasFiniteMulSupport fun f : MonicIrreducible K ↦ c f (multiplicity f.val p) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [multiplicity_zero_right, hc]
    exact Function.hasFiniteMulSupport_one
  refine ((finite_setOf_monic_dvd hp).preimage Subtype.val_injective.injOn).subset fun f hf ↦
    ⟨f.property.1, ?_⟩
  by_contra h
  exact hf (by simp only [multiplicity_eq_zero_of_not_dvd h, hc])

variable [UniqueFactorizationMonoid K[X]]

/-- The product of local factors `∏_f c f (v_f(p))` at `p = ∏_f f ^ s(f)`, when `c f 0 = 1` for
all `f`, is the finite product `∏_f c f (s(f))`. -/
theorem finprod_multiplicity_finsupp_prod_pow {c : MonicIrreducible K → ℕ → M}
    (hc : ∀ f, c f 0 = 1) (s : MonicIrreducible K →₀ ℕ) :
    ∏ᶠ f : MonicIrreducible K, c f (multiplicity f.val (s.prod fun g n ↦ g.val ^ n)) =
      s.prod c := by
  simp only [Finsupp.multiplicity_prod_pow]
  refine finprod_eq_prod_of_mulSupport_subset _ fun f hf ↦ ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  exact fun h ↦ hf (by simp only [h, hc])

/-- The degree of a monic polynomial `p` is `∑_f deg f * v_f(p)`, written multiplicatively:
`∏_f a ^ (deg f * v_f(p)) = a ^ deg p`. -/
theorem _root_.Polynomial.Monic.finprod_pow_natDegree_mul_multiplicity {p : K[X]}
    (hp : p.Monic) (a : M) :
    ∏ᶠ f : MonicIrreducible K, a ^ (f.val.natDegree * multiplicity f.val p) =
      a ^ p.natDegree := by
  obtain ⟨s, rfl⟩ := hp.exists_finsupp_prod_pow_eq
  rw [finprod_multiplicity_finsupp_prod_pow (c := fun f k ↦ a ^ (f.val.natDegree * k)) (by simp),
    Finsupp.prod, Finsupp.prod, natDegree_prod_of_monic _ _ fun g _ ↦ g.property.1.pow _,
    ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun g _ ↦ by rw [g.property.1.natDegree_pow, mul_comm]

end CommMonoid

variable [UniqueFactorizationMonoid K[X]] {R : Type*} [CommSemiring R]

/-- **Divisor sums are local.** If `c f 0 = 1` for every monic irreducible `f`, then the sum of
`∏_f c f (v_f(r))` over the monic divisors `r` of a monic polynomial `p` is
`∏_f ∑_{j ≤ v_f(p)} c f j`. -/
theorem sum_monic_dvd_finprod_multiplicity {c : MonicIrreducible K → ℕ → R}
    (hc : ∀ f, c f 0 = 1) {p : K[X]} (hp : p.Monic) :
    ∑ r ∈ (finite_setOf_monic_dvd hp.ne_zero).toFinset,
        ∏ᶠ f : MonicIrreducible K, c f (multiplicity f.val r) =
      ∏ᶠ f : MonicIrreducible K, ∑ j ∈ range (multiplicity f.val p + 1), c f j := by
  classical
  obtain ⟨s, rfl⟩ := hp.exists_finsupp_prod_pow_eq
  rw [finprod_multiplicity_finsupp_prod_pow (c := fun f k ↦ ∑ j ∈ range (k + 1), c f j)
    (by simp [hc])]
  calc
    _ = ∑ t ∈ Iic s, t.prod c := by
      refine (sum_bij (fun t _ ↦ t.prod fun g n ↦ g.val ^ n) (fun t ht ↦ ?_)
        (fun t _ u _ h ↦ finsupp_prod_pow_injective h) (fun r hr ↦ ?_)
        fun t _ ↦ (finprod_multiplicity_finsupp_prod_pow hc t).symm).symm
      · rw [Set.Finite.mem_toFinset]
        exact ⟨t.monic_prod_pow, finsupp_prod_pow_dvd_iff.mpr (mem_Iic.mp ht)⟩
      · obtain ⟨hr, hdvd⟩ := (Set.Finite.mem_toFinset _).mp hr
        obtain ⟨t, rfl⟩ := hr.exists_finsupp_prod_pow_eq
        exact ⟨t, mem_Iic.mpr (finsupp_prod_pow_dvd_iff.mp hdvd), rfl⟩
    _ = _ := by simp only [Finsupp.sum_Iic_prod _ hc, Nat.range_succ_eq_Iic]

end TauCeti.Polynomial
