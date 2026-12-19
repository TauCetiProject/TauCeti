/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Tactic.Abel

/-!
# Normalizing two-cochains by a constant one-cochain

Let `Γ` be a monoid that acts distributively on an additive commutative group `A`. For a
two-cochain `z : Γ → Γ → A`, the map `normalizeTwoCochain z` subtracts the coboundary of the
constant one-cochain with value `z 1 1`. The normalized cochain vanishes when either argument is
the identity. When `z` satisfies the cocycle identity, the normalized cochain is a two-cocycle in
the same cohomology class.

## Main definitions

* `TauCeti.normalizeTwoCochain`: the normalized two-cochain `(g, h) ↦ z g h - g • z 1 1`.

## Main results

* `TauCeti.normalizeTwoCochain_apply`: the value of the normalized two-cochain.
* `TauCeti.normalizeTwoCochain_one_left`: the normalized cochain vanishes at `g = 1`.
* `TauCeti.normalizeTwoCochain_right_one`: the normalized cochain vanishes at `h = 1`.
* `TauCeti.normalizeTwoCochain_isCocycle₂`: the normalized cochain satisfies the cocycle identity.
* `TauCeti.normalizeTwoCochain_eq_sub_const_coboundary`: the difference from `z` is a coboundary.

## References

* No external source. The roadmap item names none.
-/

public section

namespace TauCeti

variable {Γ A : Type*} [Monoid Γ] [AddCommGroup A] [DistribMulAction Γ A]

/-- The normalized two-cochain `(g, h) ↦ z g h - g • z 1 1`. It subtracts the coboundary of the
constant one-cochain with value `z 1 1`. -/
def normalizeTwoCochain (z : Γ → Γ → A) : Γ → Γ → A :=
  fun g h => z g h - g • z 1 1

/-- The value of the normalized two-cochain at `(g, h)`. -/
@[simp]
theorem normalizeTwoCochain_apply (z : Γ → Γ → A) (g h : Γ) :
    normalizeTwoCochain z g h = z g h - g • z 1 1 := by
  -- The definition unfolds to the stated formula.
  simp only [normalizeTwoCochain]

/-- A curried two-cocycle identity gives Mathlib's `groupCohomology.IsCocycle₂` for the
uncurried function. -/
theorem isCocycle₂_of_forall (z : Γ → Γ → A)
    (hz : ∀ g h k, g • z h k - z (g * h) k + z g (h * k) - z g h = 0) :
    _root_.groupCohomology.IsCocycle₂ (fun p : Γ × Γ => z p.1 p.2) := by
  intro g h k
  change z (g * h) k + z g h = g • z h k + z g (h * k)
  have e := sub_eq_zero.mp (hz g h k)
  rw [← e]
  abel

/-- The normalized two-cochain vanishes when its first argument is the identity. -/
theorem normalizeTwoCochain_one_left (z : Γ → Γ → A)
    (hz : ∀ g h k, g • z h k - z (g * h) k + z g (h * k) - z g h = 0) (h : Γ) :
    normalizeTwoCochain z 1 h = 0 := by
  rw [normalizeTwoCochain_apply, one_smul]
  exact sub_eq_zero.mpr
    (_root_.groupCohomology.map_one_fst_of_isCocycle₂ (isCocycle₂_of_forall z hz) h)

/-- The normalized two-cochain vanishes when its second argument is the identity. -/
theorem normalizeTwoCochain_right_one (z : Γ → Γ → A)
    (hz : ∀ g h k, g • z h k - z (g * h) k + z g (h * k) - z g h = 0) (g : Γ) :
    normalizeTwoCochain z g 1 = 0 := by
  rw [normalizeTwoCochain_apply]
  exact sub_eq_zero.mpr
    (_root_.groupCohomology.map_one_snd_of_isCocycle₂ (isCocycle₂_of_forall z hz) g)

/-- The normalized two-cochain satisfies the cocycle identity when `z` satisfies it. -/
theorem normalizeTwoCochain_isCocycle₂ (z : Γ → Γ → A)
    (hz : ∀ g h k, g • z h k - z (g * h) k + z g (h * k) - z g h = 0) :
    ∀ g h k, g • normalizeTwoCochain z h k - normalizeTwoCochain z (g * h) k +
      normalizeTwoCochain z g (h * k) - normalizeTwoCochain z g h = 0 := by
  intro g h k
  simp only [normalizeTwoCochain_apply, smul_sub, mul_smul]
  refine Eq.trans ?_ (hz g h k)
  abel

/-- The normalized two-cochain differs from `z` by the coboundary of the constant one-cochain
with value `z 1 1`. -/
theorem normalizeTwoCochain_eq_sub_const_coboundary (z : Γ → Γ → A) (g h : Γ) :
    normalizeTwoCochain z g h = z g h - (g • z 1 1 - z 1 1 + z 1 1) := by
  simp only [normalizeTwoCochain_apply, sub_add_cancel]

end TauCeti
