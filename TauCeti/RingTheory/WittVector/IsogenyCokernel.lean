/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Basic
public import TauCeti.Algebra.Module.PseudoCoherent.IsogenyCokernel
import TauCeti.RingTheory.WittVector.Units

/-!
# Isogeny cokernels over Witt vectors

Let `R` be a reduced commutative ring, for instance a perfect ring of characteristic `p`. Then `p`
is a nonzerodivisor of the Witt vectors `W(R)`. An *isogeny* is a map of finitely generated
projective `W(R)`-modules that becomes bijective after inverting `p`. By
`TauCeti.Module.isFPD_one_and_isTorsion'_iff_exists_isogeny`, a `W(R)`-module `Q` is the cokernel of
an isogeny exactly when every vector of `Q` is killed by a power of `p` and `Q` is `1`-fpd, that is,
has a resolution of length at most one by finitely generated projective modules.

This file shows that cokernels of isogenies are stable under base change along `W(R) → W(R')` for
reduced rings `R'`, although this map need not be flat.

Examples are the `W(R)`-modules with a Demazure filtration for the ideal `(p)`: they are `1`-fpd by
`Ideal.DemazureFiltration.isFPD_one_of_span_singleton`, which applies because `p` is a
nonzerodivisor (`WittVector.p_mem_nonZeroDivisors_of_isReduced`), and `p`-power torsion by
`Ideal.DemazureFiltration.isTorsion'_powers`. So if a quotient `W(R)ⁿ ⧸ N` carries a Demazure
filtration, then `N` is a finite projective lattice in `W(R)[1/p]ⁿ`, by
`TauCeti.ProjectiveLattice.standardOrderIsoSubmodule`.

## Main results

* `TauCeti.WittVector.isFPD_one_and_isTorsion'_baseChange`: base change of `p`-power torsion
  `1`-fpd modules along `W(R) → W(R')`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §7.
-/

public section

open scoped TensorProduct

namespace TauCeti.WittVector

open _root_.WittVector TauCeti.Module

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]

local notation "𝕎" => WittVector p

variable {Q : Type*} [AddCommGroup Q] [Module (WittVector p R) Q]

/-- **Base change of isogeny cokernels over Witt vectors.** If the `W(R)`-module `Q` is `1`-fpd and
`p`-power torsion, so is the `W(R')`-module `W(R') ⊗ Q`, for every reduced ring `R'` and every
algebra structure of `W(R')` over `W(R)`. -/
theorem isFPD_one_and_isTorsion'_baseChange (h : IsFPD (𝕎 R) Q 1)
    (hQ : Module.IsTorsion' Q (Submonoid.powers (p : 𝕎 R))) (R' : Type*) [CommRing R']
    [IsReduced R'] [Algebra (𝕎 R) (𝕎 R')] :
    IsFPD (𝕎 R') (𝕎 R' ⊗[𝕎 R] Q) 1 ∧
      Module.IsTorsion' (𝕎 R' ⊗[𝕎 R] Q) (Submonoid.powers (p : 𝕎 R')) := by
  have hp : Algebra.algebraMapSubmonoid (𝕎 R') (Submonoid.powers (p : 𝕎 R)) =
      Submonoid.powers (p : 𝕎 R') := by
    rw [Algebra.algebraMapSubmonoid_powers, map_natCast]
  rw [← hp]
  refine TauCeti.Module.isFPD_one_and_isTorsion'_baseChange h hQ (𝕎 R') ?_
  rw [hp, Submonoid.powers_le]
  exact p_mem_nonZeroDivisors_of_isReduced

end TauCeti.WittVector
