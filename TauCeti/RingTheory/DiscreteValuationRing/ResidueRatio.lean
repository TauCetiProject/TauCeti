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

If a separable scalar has a residue lift in a subalgebra, an additive map linear over that
subalgebra and preserving divisibility by powers of a uniformizer preserves ratios given
by that scalar.

Adapted from the coordinate step in New.Period.Bmax.exists_witt_ratio in the community
Riemann Hypothesis repository at bc0e48a9c6 (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace RingHom

variable {F K A D C : Type*} [Field F] [Field K] [Algebra F K]
  [CommRing A] [Algebra F A] [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
  [Algebra F D] [CommRing C]

/-- Suppose the residue of an algebraic scalar lifts to a subalgebra.
An additive operator linear over that subalgebra and preserving divisibility by
uniformizer powers preserves ratios with that scalar. -/
theorem map_eq_mul_of_residue_mem_subalgebra
    (i : A →ₐ[F] D) (res : D →+* C) {ξ : D} (hξ : Irreducible ξ)
    (hres : ∀ x : D, res x = 0 → ξ ∣ x)
    (T : Subalgebra F A) (f : A →+ A)
    (hf : ∀ t ∈ T, ∀ x : A, f (t * x) = t * f x)
    (hf_dvd : ∀ (m : ℕ) (x : A), ξ ^ m ∣ i x → ξ ^ m ∣ i (f x))
    (j : K →ₐ[F] D) {a : K} (ha : IsSeparable F a)
    (hlift : res (j a) ∈ Set.range (fun t : T ↦ res (i t))) {x y : A}
    (hxy : i x = j a * i y) : i (f x) = j a * i (f y) := by
  obtain ⟨t, ht⟩ := hlift
  have htξ : ξ ∣ (i.comp T.val) t - j a := by
    apply hres
    rwa [AlgHom.comp_apply, map_sub, sub_eq_zero]
  apply i.toRingHom.map_eq_mul_of_forall_pow_dvd hξ T.toSubmonoid f hf hf_dvd _ hxy
  intro m
  obtain ⟨s, hs⟩ := (i.comp T.val).exists_pow_dvd_map_sub_of_separable
    ha (minpoly.aeval_algHom _ j a) htξ m
  exact ⟨s, s.property, hs⟩

end RingHom
