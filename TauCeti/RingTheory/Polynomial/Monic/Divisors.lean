/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Monic divisors of a polynomial

Over a commutative domain, a nonzero polynomial has only finitely many monic divisors
(`Polynomial.finite_setOf_monic_dvd`). Over a commutative ring, a sum over the monic divisors `m` of
a monic polynomial `p` can be taken over the complementary divisors `p / m`
(`Polynomial.Monic.sum_monic_dvd_divByMonic`).
-/

public section

namespace Polynomial

/-- Over a commutative domain, a nonzero polynomial has only finitely many monic divisors. Over a
unique factorization domain this is Mathlib's `Polynomial.fintypeSubtypeMonicDvd`. -/
theorem finite_setOf_monic_dvd {R : Type*} [CommRing R] [IsDomain R] {p : R[X]} (hp : p ≠ 0) :
    {q : R[X] | q.Monic ∧ q ∣ p}.Finite := by
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  have := fintypeSubtypeMonicDvd (p.map f) ((Polynomial.map_ne_zero_iff hf).mpr hp)
  exact Set.Finite.of_injOn (t := {q : (FractionRing R)[X] | q.Monic ∧ q ∣ p.map f})
    (fun _ hq ↦ ⟨hq.1.map f, Polynomial.map_dvd f hq.2⟩) (map_injective f hf).injOn
    (Set.finite_def.mpr ⟨this⟩)

/-- A sum over the monic divisors of a monic polynomial can be taken over the complementary
divisors: `m ↦ p / m` is an involution on the monic divisors of `p`. This is the analogue for
polynomials of `Nat.sum_div_divisors`. Over a domain the finiteness hypothesis is
`Polynomial.finite_setOf_monic_dvd`. -/
theorem Monic.sum_monic_dvd_divByMonic {R M : Type*} [CommRing R] [AddCommMonoid M] {p : R[X]}
    (hp : p.Monic) (hfin : {m : R[X] | m.Monic ∧ m ∣ p}.Finite) (F : R[X] → M) :
    ∑ m ∈ hfin.toFinset, F (p /ₘ m) = ∑ r ∈ hfin.toFinset, F r := by
  have hcof {m : R[X]} (hm : m ∈ hfin.toFinset) :
      p /ₘ m ∈ hfin.toFinset ∧ p /ₘ (p /ₘ m) = m := by
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm ⊢
    obtain ⟨hm, r, rfl⟩ := hm
    have hr := hm.of_mul_monic_left hp
    rw [mul_divByMonic_cancel_left _ hm]
    exact ⟨⟨hr, dvd_mul_left r m⟩, by rw [mul_comm, mul_divByMonic_cancel_left _ hr]⟩
  exact Finset.sum_nbij' (p /ₘ ·) (p /ₘ ·) (fun m hm ↦ (hcof hm).1) (fun r hr ↦ (hcof hr).1)
    (fun m hm ↦ (hcof hm).2) (fun r hr ↦ (hcof hr).2) fun _ _ ↦ rfl

end Polynomial
