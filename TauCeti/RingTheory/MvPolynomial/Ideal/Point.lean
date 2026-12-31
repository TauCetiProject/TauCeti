/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.RingTheory.Nullstellensatz

/-!
# Ideals of rational points

For a rational point `a : σ → k` of affine space over a field `k`, the vanishing ideal
`MvPolynomial.vanishingIdeal k {a}` is the kernel of evaluation at `a`. The corresponding point
`MvPolynomial.pointToPoint a` of the prime spectrum lies in the basic open set of a polynomial
exactly when the polynomial does not vanish at `a`, and distinct rational points give distinct
points of the prime spectrum.

## Main results

* `MvPolynomial.vanishingIdeal_singleton_eq_ker_eval`: the vanishing ideal of a rational point is
  the kernel of evaluation at that point.
* `AlgHom.comap_ker_eq_vanishingIdeal_singleton`: the preimage in a polynomial ring of the
  kernel of a point of an algebra is the vanishing ideal of the corresponding point.
* `MvPolynomial.map_vanishingIdeal_singleton_eq_ker`: a surjection from a polynomial ring onto an
  algebra `A` carries the vanishing ideal of a point of `Spec A` onto the kernel of that point.
* `MvPolynomial.pointToPoint_asIdeal`: the prime attached to a point by
  `MvPolynomial.pointToPoint` is the vanishing ideal of that point.
* `MvPolynomial.pointToPoint_mem_basicOpen`: the prime of a point lies in the basic open set of a
  polynomial exactly when the polynomial does not vanish at the point.
* `MvPolynomial.pointToPoint_injective`: distinct rational points give distinct primes.

## References

* L. Alpöge and L. Sernau, grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0,
  Copyright 2026 Anthropic, PBC), `src/Lib/General/Algebra/MultivariatePolynomials.lean`
  (`New.exists_le_weight_of_mem_vanishingIdeal_pow`).
-/

public section

namespace MvPolynomial

/-- The vanishing ideal of a rational point is the kernel of evaluation at that point. -/
theorem vanishingIdeal_singleton_eq_ker_eval {σ k : Type*} [Field k] (a : σ → k) :
    vanishingIdeal k {a} = RingHom.ker (eval a) := by
  ext f
  simp only [mem_vanishingIdeal_singleton_iff, RingHom.mem_ker, aeval_eq_eval]

/-- Let `π` be an algebra map from a polynomial ring to a `k`-algebra `A`, and let `ρ : A →ₐ[k] K`
be a point of `A` with values in a field `K`. The polynomials whose image under `π` lies in the
kernel of `ρ` are those vanishing at the point with coordinates `ρ (π Xᵢ)`. -/
theorem _root_.AlgHom.comap_ker_eq_vanishingIdeal_singleton {σ k K A : Type*}
    [Field k] [Field K] [Algebra k K]
    [Semiring A] [Algebra k A] (π : MvPolynomial σ k →ₐ[k] A) (ρ : A →ₐ[k] K) :
    (RingHom.ker (ρ : A →+* K)).comap (π : MvPolynomial σ k →+* A) =
      vanishingIdeal k {fun i ↦ ρ (π (X i))} := by
  ext p
  have hp : aeval (fun i ↦ ρ (π (X i))) p = ρ (π p) :=
    (AlgHom.congr_fun (aeval_unique (ρ.comp π)) p).symm
  rw [mem_vanishingIdeal_singleton_iff, hp, Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe,
    RingHom.coe_coe]

/-- Let `π` be a surjection from a polynomial ring onto a `k`-algebra `A`, and let `ρ : A →ₐ[k] K`
be a point of `A` with values in a field `K`. The image under `π` of the vanishing ideal of the
point with coordinates `ρ (π Xᵢ)` is the kernel of `ρ`. -/
theorem map_vanishingIdeal_singleton_eq_ker {σ k K A : Type*} [Field k] [Field K] [Algebra k K]
    [Semiring A] [Algebra k A] {π : MvPolynomial σ k →ₐ[k] A} (hπ : Function.Surjective π)
    (ρ : A →ₐ[k] K) :
    (vanishingIdeal k {fun i ↦ ρ (π (X i))}).map (π : MvPolynomial σ k →+* A) =
      RingHom.ker (ρ : A →+* K) := by
  rw [← AlgHom.comap_ker_eq_vanishingIdeal_singleton,
    Ideal.map_comap_of_surjective (π : MvPolynomial σ k →+* A) hπ]

/-- The prime of the polynomial ring attached to a point `x` is the ideal of polynomials
vanishing at `x`. -/
@[simp]
theorem pointToPoint_asIdeal {σ k K : Type*} [Field k] [Field K] [Algebra k K] (x : σ → K) :
    (pointToPoint (k := k) x).asIdeal = vanishingIdeal k {x} :=
  rfl

/-- The prime of the polynomial ring attached to a point `x` lies in the basic open set of a
polynomial `p` exactly when `p` does not vanish at `x`. -/
theorem pointToPoint_mem_basicOpen {σ k K : Type*} [Field k] [Field K] [Algebra k K] (x : σ → K)
    (p : MvPolynomial σ k) : pointToPoint (k := k) x ∈ PrimeSpectrum.basicOpen p ↔ aeval x p ≠ 0 :=
  by rw [PrimeSpectrum.mem_basicOpen, pointToPoint_asIdeal, mem_vanishingIdeal_singleton_iff]

/-- Distinct rational points give distinct primes of the polynomial ring. -/
theorem pointToPoint_injective {σ K : Type*} [Field K] :
    Function.Injective (pointToPoint (σ := σ) (k := K) (K := K)) :=
  fun _ _ h ↦ vanishingIdeal_singleton_injective <| by
    simpa only [pointToPoint_asIdeal] using congr(($h).asIdeal)

end MvPolynomial
