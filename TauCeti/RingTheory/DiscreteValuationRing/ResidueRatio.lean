/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.NewtonLift
public import TauCeti.RingTheory.DiscreteValuationRing.AlgebraicRatio

/-!
# Coordinate ratios from a residue lift

Let `i : A →ₐ[F] D` be an algebra homomorphism to a discrete valuation ring with uniformizer `ξ`.
If a separable scalar `α : D` is congruent modulo `ξ` to the image of an element of a subalgebra
`T` of `A`, then an additive map linear over `T` and preserving divisibility by powers of `ξ`
preserves ratios given by `α`.

The congruence modulo `ξ`, a lift of the residue of `α` to `T`, is the input available in practice.
Newton approximation improves it to the approximations modulo every power of `ξ` required by
`RingHom.map_eq_mul_of_forall_pow_dvd`. In Fontaine's fixed-ratio theorem this applies to the
coordinate operators of a chart, which are linear only over a subring of the period ring.

Adapted from the coordinate step in New.Period.Bmax.exists_witt_ratio in the community
Riemann Hypothesis repository at bc0e48a9c6 (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace AlgHom

variable {F A D : Type*} [CommRing F] [CommRing A] [Algebra F A]
  [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Algebra F D]

/-- Suppose a separable scalar `α` is congruent modulo the uniformizer `ξ` to the image of an
element of a subalgebra `T`. An additive operator linear over `T` and preserving divisibility by
powers of `ξ` preserves ratios with `α`.

Given a ring homomorphism `res` out of `D` whose kernel consists of multiples of `ξ`, the hypothesis
`hlift` says that `res α` lifts to `T`. -/
theorem map_eq_mul_of_residue_mem_subalgebra (i : A →ₐ[F] D) {ξ : D} (hξ : Irreducible ξ)
    (T : Subalgebra F A) (f : A →+ A)
    (hf : ∀ t ∈ T, ∀ x : A, f (t * x) = t * f x)
    (hf_dvd : ∀ (m : ℕ) (x : A), ξ ^ m ∣ i x → ξ ^ m ∣ i (f x))
    {α : D} (hα : IsSeparable F α) (hlift : ∃ t ∈ T, ξ ∣ i t - α) {x y : A}
    (hxy : i x = α * i y) : i (f x) = α * i (f y) := by
  obtain ⟨t, htT, ht⟩ := hlift
  refine i.toRingHom.map_eq_mul_of_forall_pow_dvd hξ T.toSubmonoid f hf hf_dvd (fun m ↦ ?_) hxy
  obtain ⟨s, hs⟩ := (i.comp T.val).exists_pow_dvd_map_sub_of_separable (t := ⟨t, htT⟩)
    hα (minpoly.aeval F α) ht m
  exact ⟨s, s.property, hs⟩

end AlgHom
