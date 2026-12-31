/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Invariant.Defs

import TauCeti.GroupTheory.GroupAction.Orbit.Finset
import TauCeti.RingTheory.IntegralClosure.Action.Basic
import TauCeti.RingTheory.Invariant.Basic

/-!
# Integrality over the invariants and finite orbits

Let a group `G` act on a commutative ring `B` by ring automorphisms. For a commutative
semiring `A` and an `A`-algebra structure on `B`, `Algebra.IsInvariant A B G` says that every
fixed element lies in the image of `A`. This inclusion suffices to lift a finite orbit product.
Conversely, `SMulCommClass G A B` makes every element of the image fixed. This direction alone
suffices for the orbit of a root to consist of roots, even for a monoid action. In a domain,
`IsIntegral.finite_orbit` in `TauCeti.RingTheory.IntegralClosure.Action.Basic` then gives
finiteness of the orbit of each integral element.

For finite groups, integrality is Mathlib's `Algebra.IsInvariant.isIntegral`. For minimal
polynomials over a ring of invariants, see `TauCeti.RingTheory.Invariant.Minpoly`.

## Main results

* `TauCeti.Algebra.IsInvariant.isIntegral_of_finite_orbit`: if all fixed elements come from the
  base ring, each element with finite orbit is integral over it.
* `TauCeti.Algebra.IsInvariant.isIntegral_iff_finite_orbit`: if `B` is a domain and the image of
  the base ring is exactly the fixed ring, integrality is equivalent to finiteness of the orbit.

## References

* [S. Lang, *Algebra*][serge_lang_algebra], Chapter VI, §1, Theorem 1.8 (Artin's theorem), whose
  proof uses orbit polynomials.
-/

public section

open MulAction

namespace TauCeti.Algebra.IsInvariant

variable {B G : Type*} [CommRing B] [Group G] [MulSemiringAction G B] {x : B}

variable (A : Type*) [CommRing A] [Algebra A B] [Algebra.IsInvariant A B G]

/-- If all fixed elements come from the base ring, each element with finite orbit is integral
over that ring. -/
theorem isIntegral_of_finite_orbit (hx : (orbit G x).Finite) : IsIntegral A x := by
  classical
  exact hx.toFinset.isIntegral_of_forall_smul_eq_of_mem (G := G) hx.smul_orbit_toFinset
    (hx.mem_toFinset.mpr (mem_orbit_self x))

variable (G) in
/-- **An element of a domain is integral over the invariants exactly when its orbit is finite.** -/
theorem isIntegral_iff_finite_orbit [IsDomain B] [SMulCommClass G A B] :
    IsIntegral A x ↔ (orbit G x).Finite :=
  ⟨fun hx ↦ hx.finite_orbit G, isIntegral_of_finite_orbit A⟩

end TauCeti.Algebra.IsInvariant
