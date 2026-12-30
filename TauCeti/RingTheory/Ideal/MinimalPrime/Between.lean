/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-!
# Minimal primes of a larger ideal

A prime `p` that is minimal over an ideal `I` is also minimal over every ideal `J` with
`I ≤ J ≤ p`. Geometrically, a component of `V(I)` contained in a closed subscheme `V(J)` of `V(I)`
is a component of `V(J)`.

## Main results

* `Ideal.mem_minimalPrimes_of_le`: the statement above.
-/

public section

namespace Ideal

/-- A prime minimal over `I` is minimal over every ideal `J` between `I` and the prime. -/
theorem mem_minimalPrimes_of_le {R : Type*} [CommSemiring R] {I J p : Ideal R}
    (hp : p ∈ I.minimalPrimes) (hIJ : I ≤ J) (hJp : J ≤ p) : p ∈ J.minimalPrimes :=
  ⟨⟨hp.1.1, hJp⟩, fun _ hr hrp ↦ hp.2 ⟨hr.1, hIJ.trans hr.2⟩ hrp⟩

end Ideal
