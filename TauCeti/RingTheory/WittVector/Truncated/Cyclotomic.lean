/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Truncated.Teichmuller
public import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

import TauCeti.RingTheory.WittVector.Teichmuller.Cyclotomic

/-!
# Cyclotomic sums in truncated Witt rings

Truncating the cyclotomic sum of Teichmüller representatives gives `V(1)` at each
positive length, even over rings with `p`-torsion.
-/

public section

namespace TruncatedWittVector

open Finset

/-- If `1 + z + ⋯ + z^(p-1) = 0`, then `1 + [z] + ⋯ + [z]^(p-1) = V(1)` at each positive
length, where `[z]` is the Teichmüller representative. -/
theorem geom_sum_teichmuller_eq_verschiebung_one {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommRing A] {z : A} (hz : ∑ j ∈ range p, z ^ j = 0) (r : ℕ) :
    ∑ j ∈ range p, teichmuller p (r + 1) z ^ j = verschiebung r 1 := by
  simpa only [map_sum, map_pow, wittVector_truncate_teichmuller,
    ← verschiebung_wittVector_truncate, map_one] using
    congrArg (WittVector.truncate (r + 1)) (WittVector.geom_sum_teichmuller_eq_verschiebung_one hz)

end TruncatedWittVector
