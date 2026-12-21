/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing

import TauCeti.RingTheory.PowerSeries.Evaluation

/-!
# Finitely many zeros of a power series over a discrete valuation ring

Let `O` be a discrete valuation ring complete for its maximal ideal, and let `L` be a domain
containing `O`, in which `O` is torsion-free. An `O`-algebra map `φ : O⟦X⟧ → L` is a point at which
power series are evaluated, `X` going to `φ X`; for the Iwasawa algebra `O⟦T⟧` the points
`T ↦ ζ - 1`, with `ζ` a root of unity of `p`-power order, are the finite characters of `ℤ_p`.

A nonzero power series `f` vanishes at only finitely many such points: there are at most `λ(f)`
values `φ X` with `φ f = 0`, where `λ(f)` is the λ-invariant
(`PowerSeries.lambdaInvariant`). Indeed Weierstrass preparation writes
`f = C (π ^ μ(f)) * u * P` with `u` a unit and `P` a distinguished polynomial of degree `λ(f)`
(`PowerSeries.exists_pow_mul_distinguished_mul_unit`). The map `φ` sends the uniformiser power to
a nonzero element of `L`, because `O` is torsion-free in `L`, and the unit `u` to a unit, while it
evaluates the polynomial `P` at `φ X` (`PowerSeries.algHom_coe_eq_aeval`). So `φ f = 0` forces
`φ X` to be one of the at most `λ(f)` roots of `P` in `L`.

Consequently a power series killed by infinitely many such points is zero. This is how an element
of the Iwasawa algebra that vanishes at all finite characters of one conductor parity is shown to
be zero. No topology on `L` is used, and the bound holds for every domain `L`; over a complete
normed field the analytic counterpart is Strassmann's theorem
`TauCeti.PowerSeries.IsRestricted.eq_zero_of_infinite_of_evalAt_eq_zero`.

## Main results

* `PowerSeries.encard_setOf_algHom_eq_zero_le_lambdaInvariant`: a nonzero power series vanishes
  at no more than `λ(f)` points `φ X`.
* `PowerSeries.finite_setOf_algHom_eq_zero`: the set of these points is finite.
* `PowerSeries.eq_zero_of_infinite_setOf_algHom_eq_zero`: a power series vanishing at infinitely
  many points is zero.

## References

* L. Washington, *Introduction to Cyclotomic Fields*, second edition, GTM 83, §7.1, Theorem 7.3
  and the remark following it that a nonzero power series has only finitely many zeros in the open
  unit disc.
-/

public section

open IsLocalRing Polynomial
open scoped PowerSeries

namespace PowerSeries

variable {O L : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [CommRing L] [IsDomain L] [Algebra O L]
  [Module.IsTorsionFree O L]

/-- **A nonzero power series has at most `λ(f)` zeros.** Over a discrete valuation ring `O`
complete for its maximal ideal, let `f ≠ 0` be a power series and `L` a domain in which `O` is
torsion-free. There are at most `λ(f)` elements `s ∈ L` such that some `O`-algebra map
`φ : O⟦X⟧ → L` with `φ X = s` kills `f`. -/
theorem encard_setOf_algHom_eq_zero_le_lambdaInvariant {f : O⟦X⟧} (hf : f ≠ 0) :
    {s : L | ∃ φ : O⟦X⟧ →ₐ[O] L, φ X = s ∧ φ f = 0}.encard ≤ f.lambdaInvariant := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, P, u, -, hdeg, hP, hfP⟩ := exists_pow_mul_distinguished_mul_unit hπ hf
  -- Every such `s` is a root of the distinguished polynomial `P` of the Weierstrass preparation.
  have hsub : {s : L | ∃ φ : O⟦X⟧ →ₐ[O] L, φ X = s ∧ φ f = 0} ⊆
      ((P.map (algebraMap O L)).roots.toFinset : Set L) := by
    rintro _ ⟨φ, rfl, hφ⟩
    have hC : φ (C (π ^ m)) = algebraMap O L (π ^ m) := by
      simpa using φ.commutes (π ^ m)
    rw [hfP, map_mul, map_mul, algHom_coe_eq_aeval, hC] at hφ
    simpa [mem_roots (hP.monic.map _).ne_zero, hπ.ne_zero, (u.isUnit.map φ).ne_zero, aeval_def,
      eval_map] using hφ
  calc _ ≤ ((P.map (algebraMap O L)).roots.toFinset : Set L).encard := Set.encard_le_encard hsub
    _ = (P.map (algebraMap O L)).roots.toFinset.card := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ f.lambdaInvariant := by
      rw [← hdeg, Nat.cast_le]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

/-- **A nonzero power series has finitely many zeros.** Over a discrete valuation ring `O`
complete for its maximal ideal, the elements `s` of a domain `L`, in which `O` is torsion-free,
at which some `O`-algebra map `φ : O⟦X⟧ → L` with `φ X = s` kills a nonzero `f` form a finite
set. -/
theorem finite_setOf_algHom_eq_zero {f : O⟦X⟧} (hf : f ≠ 0) :
    {s : L | ∃ φ : O⟦X⟧ →ₐ[O] L, φ X = s ∧ φ f = 0}.Finite :=
  Set.finite_of_encard_le_coe (encard_setOf_algHom_eq_zero_le_lambdaInvariant hf)

/-- **A power series with infinitely many zeros is zero.** Over a discrete valuation ring `O`
complete for its maximal ideal, if the `O`-algebra maps `φ : O⟦X⟧ → L` to a domain `L`, in which
`O` is torsion-free, that kill `f` take infinitely many values `φ X`, then `f = 0`. -/
theorem eq_zero_of_infinite_setOf_algHom_eq_zero {f : O⟦X⟧}
    (h : {s : L | ∃ φ : O⟦X⟧ →ₐ[O] L, φ X = s ∧ φ f = 0}.Infinite) : f = 0 := by
  by_contra hf
  exact h (finite_setOf_algHom_eq_zero hf)

end PowerSeries
