/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.Algebra.Ring.NegOnePow

/-!
# The twisted endomorphism of Laurent series

Let `ρ` be an endomorphism of a commutative ring `S`. This file defines the endomorphism

`∑ aₙ Xⁿ ↦ ∑ (-1)ⁿ ρ(aₙ) Xⁿ`

of `S⸨X⸩`, which acts on the coefficients by `ρ` and sends `X` to `-X`. If `ρ` is an involution, it
is an involution. The unitary loop groups over `S⸨X⸩` are formed for this involution.

## Main definitions

* `TauCeti.LaurentSeries.loopTwist`: the endomorphism of `S⸨X⸩` given by an endomorphism of `S` and
  `X ↦ -X`.

## Main results

* `TauCeti.LaurentSeries.loopTwist_involutive`: the twisted endomorphism of an involution is an
  involution.
* `TauCeti.LaurentSeries.mapRingHom_loopTwist`: compatibility with homomorphisms of coefficient
  rings.
-/

public section

open LaurentSeries

namespace TauCeti.LaurentSeries

variable {S T : Type*} [CommRing S] [CommRing T]

/-- The endomorphism `∑ aₙ Xⁿ ↦ ∑ (-1)ⁿ ρ(aₙ) Xⁿ` of `S⸨X⸩`: it acts on the coefficients by `ρ` and
sends `X` to `-X`. -/
noncomputable def loopTwist (ρ : S →+* S) : S⸨X⸩ →+* S⸨X⸩ :=
  (LaurentSeries.rescale (-1 : Sˣ) : S⸨X⸩ →+* S⸨X⸩).comp (HahnSeries.mapRingHom ρ)

variable (ρ : S →+* S)

/-- The coefficients of the twisted endomorphism. -/
@[simp]
theorem coeff_loopTwist (f : S⸨X⸩) (n : ℤ) :
    (loopTwist ρ f).coeff n = ((-1 : Sˣ) ^ n : Sˣ) * ρ (f.coeff n) := by
  simp [loopTwist]

/-- The twisted endomorphism on monomials. -/
@[simp]
theorem loopTwist_single (n : ℤ) (a : S) :
    loopTwist ρ (HahnSeries.single n a) = HahnSeries.single n (((-1 : Sˣ) ^ n : Sˣ) * ρ a) := by
  simp [loopTwist, LaurentSeries.rescale_single]

/-- The twisted endomorphism acts on constant series by the endomorphism of the coefficients. -/
theorem loopTwist_C (a : S) : loopTwist ρ (HahnSeries.C a) = HahnSeries.C (ρ a) := by
  simp [HahnSeries.C_apply, loopTwist_single]

/-- The twisted endomorphism fixes the constant series of the elements that `ρ` fixes. -/
theorem loopTwist_C_of_eq {ρ : S →+* S} {a : S} (ha : ρ a = a) :
    loopTwist ρ (HahnSeries.C a) = HahnSeries.C a := by
  rw [loopTwist_C, ha]

/-- The twisted endomorphism sends `X` to `-X`. -/
theorem loopTwist_unitX :
    loopTwist ρ (LaurentSeries.unitX : S⸨X⸩ˣ) = -(LaurentSeries.unitX : S⸨X⸩ˣ) := by
  simp [loopTwist_single]

variable {ρ}

/-- The twisted endomorphism of an involution is an involution. -/
theorem loopTwist_involutive (hρ : Function.Involutive ρ) : Function.Involutive (loopTwist ρ) := by
  intro f
  ext n
  simp [hρ _, map_val_neg_one_zpow, ← mul_assoc, ← Units.val_mul, ← mul_zpow,
    -Units.val_zpow_eq_zpow_val]

/-- The twisted endomorphisms are compatible with homomorphisms of coefficient rings. -/
theorem mapRingHom_loopTwist {τ : T →+* T} {φ : S →+* T} (h : ∀ a, φ (ρ a) = τ (φ a)) (f : S⸨X⸩) :
    HahnSeries.mapRingHom φ (loopTwist ρ f) = loopTwist τ (HahnSeries.mapRingHom φ f) := by
  ext n
  simp [h, map_val_neg_one_zpow]

end TauCeti.LaurentSeries
