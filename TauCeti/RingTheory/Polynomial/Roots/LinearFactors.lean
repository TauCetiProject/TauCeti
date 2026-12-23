/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Roots

/-!
# Linear factors and their multiplicities

Mapping the roots of a split product of powers of linear factors preserves their
multiplicities in the resulting polynomial.

Adapted from `src/Lib/LocalGL/Green/LabelCharacters.lean` and
`src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean` of the community Riemann Hypothesis
repository at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Polynomial

/-- For a product of powers of linear factors, applying a function to its roots in an extension
field and forming the resulting polynomial preserves the indicated multiplicities. -/
theorem prod_map_aroots_prod_X_sub_C_pow {ι k K L : Type*} [Fintype ι] [Field k] [Field K]
    [Algebra k K] [CommRing L] (α : ι → k) (e : ι → ℕ) (g : K → L) :
    (((∏ i : ι, (X - C (α i)) ^ e i).aroots K).map fun y ↦ X - C (g y)).prod =
      ∏ i : ι, (X - C (g (algebraMap k K (α i)))) ^ e i := by
  rw [aroots, Polynomial.map_prod]
  simp_rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
  rw [roots_prod_X_sub_C_pow, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
  simp [Multiset.map_nsmul, Multiset.prod_nsmul]

end Polynomial
