/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.FieldTheory.Perfect

/-!
# Group actions on perfect rings commute with `p`-th roots

Let a monoid `G` act on a perfect ring `R` of exponential characteristic `p` by ring
endomorphisms. Every ring endomorphism commutes with the `p`-th root map
`(frobeniusEquiv R p).symm` and its iterates (Mathlib's `RingHom.map_frobeniusEquiv_symm` and
`RingHom.map_iterate_frobeniusEquiv_symm`), so the action of `G` commutes with the `p`-th and
`p ^ n`-th root maps of `R`. For instance a Galois group acting on a
field acts on its tilt, and this action commutes with the `p`-th roots of the tilt. Consequently
the `p`-th root of a fixed element is fixed, and the fixed subring of an action on a perfect ring
is perfect.

## Main results

* `MulSemiringAction.frobeniusEquiv_symm_smul`: `(g • x) ^ (1 / p) = g • x ^ (1 / p)`.
* `MulSemiringAction.iterate_frobeniusEquiv_symm_smul`: the same for `p ^ n`-th roots.
* `MulSemiringAction.perfectRing_fixedPoints`: the fixed subring of a perfect commutative ring is
  perfect.
-/

public section

namespace MulSemiringAction

variable {G R : Type*} [Monoid G] [CommSemiring R] [MulSemiringAction G R] (p : ℕ) [ExpChar R p]
  [PerfectRing R p]

/-- The action of a monoid by ring endomorphisms of a perfect ring commutes with its `p`-th root
map. -/
@[simp]
theorem frobeniusEquiv_symm_smul (g : G) (x : R) :
    (frobeniusEquiv R p).symm (g • x) = g • (frobeniusEquiv R p).symm x :=
  (RingHom.map_frobeniusEquiv_symm p (toRingHom G R g) x).symm

/-- The action of a monoid by ring endomorphisms of a perfect ring commutes with its `p ^ n`-th
root maps. -/
@[simp]
theorem iterate_frobeniusEquiv_symm_smul (g : G) (x : R) (n : ℕ) :
    (frobeniusEquiv R p).symm^[n] (g • x) = g • (frobeniusEquiv R p).symm^[n] x :=
  (RingHom.map_iterate_frobeniusEquiv_symm p (toRingHom G R g) n x).symm

/-- **The fixed subring of a perfect ring is perfect.** For a monoid acting by ring endomorphisms
on a perfect commutative ring of exponential characteristic `p`, the `p`-th root of a fixed element
is fixed. -/
instance perfectRing_fixedPoints {S : Type*} [CommRing S] [MulSemiringAction G S] [ExpChar S p]
    [PerfectRing S p] : PerfectRing (FixedPoints.subring S G) p where
  bijective_frobenius := by
    refine ⟨fun x y h ↦ Subtype.ext (injective_frobenius S p (congrArg Subtype.val h)),
      fun x ↦ ⟨⟨(frobeniusEquiv S p).symm x, fun g ↦ ?_⟩, Subtype.ext ?_⟩⟩
    · rw [← frobeniusEquiv_symm_smul, x.property g]
    · exact frobenius_apply_frobeniusEquiv_symm S p x

end MulSemiringAction
