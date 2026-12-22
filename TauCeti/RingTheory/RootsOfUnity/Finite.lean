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

/-- **Roots of `y ^ (#k - 1) = 1` via an injective multiplicative map from a finite group with
zero.** For a finite commutative group with zero `k` (such as a finite field) and an injective
monoid homomorphism `μ : k →* R` into an integral domain `R`, an element `y : R` satisfies
`y ^ (Nat.card k - 1) = 1` if and only if `y = μ x` for some unit `x : kˣ`. -/
theorem pow_natCard_sub_one_eq_one_iff_exists {k R : Type*} [CommGroupWithZero k] [Finite k]
    [CommRing R] [IsDomain R] (μ : k →* R) (hμ : Function.Injective μ) (y : R) :
    y ^ (Nat.card k - 1) = 1 ↔ ∃ x : kˣ, μ (x : k) = y := by
  have : NeZero (Nat.card k - 1) := ⟨(Nat.sub_pos_of_lt Finite.one_lt_card).ne'⟩
  let f : kˣ →* rootsOfUnity (Nat.card k - 1) R :=
    (restrictRootsOfUnity μ (Nat.card k - 1)).comp
      (TauCeti.rootsOfUnityEquivUnits k).symm.toMonoidHom
  have hval (x : kˣ) : ((f x : Rˣ) : R) = μ (x : k) := by
    simp [f, ← TauCeti.rootsOfUnityEquivUnits_apply]
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hf : Function.Injective f :=
      (TauCeti.restrictRootsOfUnity_injective μ (Nat.card k - 1) hμ).comp
        (TauCeti.rootsOfUnityEquivUnits k).symm.injective
    have hcard : Nat.card (rootsOfUnity (Nat.card k - 1) R) ≤ Nat.card kˣ := by
      simpa [Nat.card_units] using card_rootsOfUnity R (Nat.card k - 1)
    obtain ⟨x, hx⟩ := (hf.bijective_of_nat_card_le hcard).2 (rootsOfUnity.mkOfPowEq y hy)
    exact ⟨x, (hval x).symm.trans (by
      simpa using congrArg (fun u : rootsOfUnity _ R ↦ ((u : Rˣ) : R)) hx)⟩
  · have hfx := (mem_rootsOfUnity' (Nat.card k - 1) (f x : Rˣ)).mp (f x).prop
    simpa [hval, hx] using hfx

end MonoidHom
