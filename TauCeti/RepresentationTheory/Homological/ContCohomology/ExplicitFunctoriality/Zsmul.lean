/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

/-!
# Integer multiples as coefficient maps on explicit continuous cohomology

A coefficient map which is multiplication by an integer `k` on a topological `G`-module `M` induces
multiplication by `k` on explicit `H¹(G, M)`. For a natural number this is
`TauCeti.ContCohomology.explicitCoeff1_eq_nsmul`.

## Main results

* `TauCeti.ContCohomology.explicitCoeff1_eq_zsmul`: multiplication by an integer on coefficients
  induces multiplication by that integer on `H¹`.
-/

public section

namespace TauCeti.ContCohomology

variable (G : Type*) [Monoid G] [TopologicalSpace G]
  (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- A coefficient map which is multiplication by an integer `k` on `M` induces multiplication by `k`
on explicit `H¹`: the class of a `1`-cocycle `c` goes to the class of `k • c`. -/
theorem explicitCoeff1_eq_zsmul (f : M →+[G] M) (hf : Continuous f) {k : ℤ}
    (hk : ∀ m, f m = k • m) (x : H1 G M) : explicitCoeff1 G M f hf x = k • x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [explicitCoeff1_mk, ← QuotientAddGroup.mk_zsmul]
    congr 1
    ext g
    exact (cocyclesMap1_apply _ _ _ _ _ _ _ _ c g).trans (hk _)

end TauCeti.ContCohomology
