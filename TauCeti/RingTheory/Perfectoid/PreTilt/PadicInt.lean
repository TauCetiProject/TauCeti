/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfection
public import TauCeti.RingTheory.WittVector.PadicInt

/-!
# `A_inf` as an algebra over the `p`-adic integers

Let `A` be a commutative ring in which `p` is not a unit. The tilt `A♭` is a perfect ring of
characteristic `p`, so `A_inf = W(A♭)` is an algebra over `ℤ_[p] = W(𝔽_p)`. The structure is a
scoped instance in `TauCeti.Perfectoid.ACris`, because the period rings of `A` are the main use of
it: their `ℤ_[p]`-algebra structures are built on this one.

## Main definitions

* `TauCeti.Perfectoid.ACris.instAlgebraPadicIntWittVectorPreTilt`: the ring `W(A♭)` as a
  `ℤ_[p]`-algebra.
-/

public section

namespace TauCeti.Perfectoid.ACris

/-- The ring `A_inf = W(A♭)` is a `ℤ_[p]`-algebra, through `ℤ_[p] = W(𝔽_p) → W(A♭)`. -/
noncomputable scoped instance instAlgebraPadicIntWittVectorPreTilt (p : ℕ) [Fact p.Prime]
    (A : Type*) [CommRing A] [Fact ¬IsUnit (p : A)] : Algebra ℤ_[p] (WittVector p (PreTilt A p)) :=
  (TauCeti.WittVector.padicIntHom p (PreTilt A p)).toAlgebra

end TauCeti.Perfectoid.ACris
