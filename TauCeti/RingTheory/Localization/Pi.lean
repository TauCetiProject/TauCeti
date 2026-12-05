/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing

import TauCeti.Algebra.GroupWithZero.Pi

/-!
# Localizations of products of domains

Let `{Vᵢ}` be a family of integral domains and `L` a localization of the product `Π i, V i` at a
submonoid `M` of non-zero-divisors. Each coordinate projection `Π i, V i →+* V i` sends elements
of `M` to nonzero elements of `V i` and therefore induces a ring homomorphism
`L →+* FractionRing (V i)` compatible with `algebraMap`. Together these homomorphisms are jointly
injective.

## Main results

* `IsLocalization.exists_jointly_injective_fractionRing`: a localization `L` of `Π i, V i` at a
  submonoid of non-zero-divisors admits a jointly injective family of ring homomorphisms
  `L →+* FractionRing (V i)` compatible with `algebraMap`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Primitive/ComparisonTheorem.lean`
(`New.Variety.PadicTest.bijective_generic_points`).
-/

public section

namespace IsLocalization

/-- For domains `{Vᵢ}` and a localization `L` of `Π i, V i` at a submonoid `M` of non-zero-divisors,
the coordinate projections induce a jointly injective family `L →+* FractionRing (V i)`. -/
theorem exists_jointly_injective_fractionRing {ι : Type*} {V : ι → Type*} [∀ i, CommRing (V i)]
    [∀ i, IsDomain (V i)] (M : Submonoid (∀ i, V i)) (hM : M ≤ nonZeroDivisors (∀ i, V i))
    (L : Type*) [CommRing L] [Algebra (∀ i, V i) L] [IsLocalization M L] :
    ∃ φ : ∀ i, L →+* FractionRing (V i),
      (∀ i r, φ i (algebraMap (∀ k, V k) L r) = algebraMap (V i) (FractionRing (V i)) (r i)) ∧
      (∀ t : L, (∀ i, φ i t = 0) → t = 0) := by
  have hunit (i : ι) (m : M) :
      IsUnit (((algebraMap (V i) (FractionRing (V i))).comp (Pi.evalRingHom V i)) m.val) :=
    IsUnit.mk0 _ <| (map_ne_zero_iff _ (IsFractionRing.injective (V i) _)).mpr <|
      nonZeroDivisors.ne_zero (Pi.mem_nonZeroDivisors_iff.mp (hM m.property) i)
  refine ⟨fun i ↦ IsLocalization.lift (M := M) (hunit i),
    fun i r ↦ IsLocalization.lift_eq (hunit i) r, fun t ht ↦ ?_⟩
  obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj M t
  have hr : r = 0 := funext fun i ↦ by
    have hspec := congrArg (IsLocalization.lift (M := M) (hunit i)) hrm
    rw [map_mul, ht i, zero_mul] at hspec
    exact (injective_iff_map_eq_zero _).mp (IsFractionRing.injective (V i) _) _
      ((IsLocalization.lift_eq (hunit i) r).symm.trans hspec.symm)
  rw [hr, map_zero] at hrm
  exact (IsLocalization.map_units L m).mul_left_eq_zero.mp hrm

end IsLocalization
