/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The units of a finite group with zero are its roots of unity

For a finite commutative group with zero `F` with `q` elements, the unit group `Fˣ` has `q - 1`
elements, so every unit satisfies `x ^ (q - 1) = 1` and the group `μ_{q-1}` of `(q-1)`-st roots
of unity is all of `Fˣ`. This file records that identification. The main example is the
multiplicative structure of a finite field.

Mathlib has the statement for the prime fields (`ZMod.rootsOfUnity_eq_top`); the version here is
for an arbitrary commutative group with zero and is indexed by `Nat.card`. No finiteness
assumption is needed: for an infinite `F` both `Nat.card F - 1` and `Nat.card Fˣ` are `0`, and
`μ_0 = Fˣ` holds trivially.

## Main results

* `TauCeti.rootsOfUnity_natCard_sub_one_eq_top` and `TauCeti.rootsOfUnityEquivUnits`: the
  `(q-1)`-st roots of unity of `F` are exactly its units.
* `MonoidHom.unitsEquivRootsOfUnity` identifies the units of the source with the
  `(#k - 1)`-st roots of unity in the target.
* `MonoidHom.pow_natCard_sub_one_eq_one_iff_exists`: for an injective multiplicative map
  `μ : k →* R` from a finite commutative group with zero `k` into an integral domain `R`, the
  `(#k - 1)`-st roots of unity in `R` are precisely the images `μ x` for `x : kˣ`.

## Provenance

`MonoidHom.pow_natCard_sub_one_eq_one_iff_exists` is adapted from
`New.Lift.exists_flatFq_teichmuller_eq` in
`grh/src/Lib/PadicHodge/Kisin/KummerChartExistence.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from Teichmüller maps on finite fields to
arbitrary injective monoid homomorphisms from a finite commutative group with zero.
-/

public section

noncomputable section

namespace TauCeti

variable (F : Type*) [CommGroupWithZero F]

/-- **Every unit of a finite commutative group with zero with `q` elements is a `(q-1)`-st root
of unity**; in particular every unit of a finite field is. -/
theorem rootsOfUnity_natCard_sub_one_eq_top : rootsOfUnity (Nat.card F - 1) F = ⊤ := by
  ext
  simp [mem_rootsOfUnity, ← Nat.card_units]

/-- The `(q-1)`-st roots of unity of a finite commutative group with zero with `q` elements, a
finite field for instance, are its units. -/
def rootsOfUnityEquivUnits : rootsOfUnity (Nat.card F - 1) F ≃* Fˣ :=
  (MulEquiv.subgroupCongr (rootsOfUnity_natCard_sub_one_eq_top F)).trans Subgroup.topEquiv

@[simp]
theorem rootsOfUnityEquivUnits_apply (ζ : rootsOfUnity (Nat.card F - 1) F) :
    rootsOfUnityEquivUnits F ζ = (ζ : Fˣ) := by
  simp [rootsOfUnityEquivUnits]

end TauCeti

namespace MonoidHom

variable {k R : Type*} [CommGroupWithZero k] [Finite k] [CommRing R] [IsDomain R]

/-- An injective monoid homomorphism from a finite commutative group with zero to a domain
identifies the units of the source with the `(#k - 1)`-st roots of unity of the target. -/
noncomputable def unitsEquivRootsOfUnity (μ : k →* R) (hμ : Function.Injective μ) :
    kˣ ≃* rootsOfUnity (Nat.card k - 1) R := by
  let e := MonoidHom.ofInjective (Units.map_injective hμ)
  letI : Finite (Units.map μ).range := Finite.of_equiv _ e.toEquiv
  have hcard : Nat.card (Units.map μ).range = Nat.card k - 1 :=
    (Nat.card_congr e.toEquiv).symm.trans (Nat.card_units k)
  exact e.trans (MulEquiv.subgroupCongr ((Units.map μ).range.eq_rootsOfUnity_natCard.trans
    (congrArg (fun n ↦ rootsOfUnity n R) hcard)))

/-- The equivalence on roots of unity sends a unit to its image under the monoid homomorphism. -/
@[simp]
theorem coe_unitsEquivRootsOfUnity_apply (μ : k →* R) (hμ : Function.Injective μ) (x : kˣ) :
    ((μ.unitsEquivRootsOfUnity hμ x : Rˣ) : R) = μ (x : k) := by
  rw [unitsEquivRootsOfUnity, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MonoidHom.ofInjective_apply, Units.coe_map]

/-- The unit corresponding to a root of unity maps back to that root. -/
@[simp]
theorem apply_unitsEquivRootsOfUnity_symm (μ : k →* R) (hμ : Function.Injective μ)
    (ζ : rootsOfUnity (Nat.card k - 1) R) :
    μ (((μ.unitsEquivRootsOfUnity hμ).symm ζ : kˣ) : k) = ((ζ : Rˣ) : R) := by
  rw [← μ.coe_unitsEquivRootsOfUnity_apply hμ, MulEquiv.apply_symm_apply]

/-- **Roots of `y ^ (#k - 1) = 1` via an injective multiplicative map from a finite group with
zero.** For a finite commutative group with zero `k` (such as a finite field) and an injective
monoid homomorphism `μ : k →* R` into an integral domain `R`, an element `y : R` satisfies
`y ^ (Nat.card k - 1) = 1` if and only if `y = μ x` for some unit `x : kˣ`. -/
theorem pow_natCard_sub_one_eq_one_iff_exists (μ : k →* R) (hμ : Function.Injective μ) (y : R) :
    y ^ (Nat.card k - 1) = 1 ↔ ∃ x : kˣ, μ (x : k) = y := by
  have : NeZero (Nat.card k - 1) := ⟨(Nat.sub_pos_of_lt Finite.one_lt_card).ne'⟩
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨x, heq⟩ := (μ.unitsEquivRootsOfUnity hμ).surjective
      (rootsOfUnity.mkOfPowEq y hy)
    exact ⟨x, by rw [← μ.coe_unitsEquivRootsOfUnity_apply hμ, heq, rootsOfUnity.coe_mkOfPowEq]⟩
  · have h := (mem_rootsOfUnity' _ _).mp (μ.unitsEquivRootsOfUnity hμ x).property
    simpa only [coe_unitsEquivRootsOfUnity_apply, hx] using h

end MonoidHom
