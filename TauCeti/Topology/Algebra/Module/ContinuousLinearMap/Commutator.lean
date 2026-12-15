/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Commutators acting on a map by scalars

Let a group `G` act on a topological module `X` through a monoid homomorphism
`ω : G →* (X →L[R] X)`. If `g` and `h` transform a map `L : X → Y` by scalars,
`L (ω g x) = z_g • L x` and `L (ω h x) = z_h • L x`, then their commutator fixes it:
`L (ω ⁅g, h⁆ x) = L x`. The scalars of `g` and `g⁻¹` cancel, as do those of `h` and `h⁻¹`.

## Main results

* `MonoidHom.apply_commutatorElement_apply_of_eq_smul`: a commutator of elements transforming a
  map by scalars fixes it.

## References

Extracted from the proof of `New.Space.Splitting.zeroTerm_omega` in
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open scoped commutatorElement

namespace MonoidHom

variable {G R X Y K : Type*} [Group G] [Semiring R] [TopologicalSpace X] [AddCommMonoid X]
  [Module R X] [Monoid K] [MulAction K Y] [SMulCommClass K K Y]

/-- If `g` and `h` transform a map `L : X → Y` by scalars along `ω : G →* (X →L[R] X)`,
`L (ω g x) = z_g • L x` and `L (ω h x) = z_h • L x`, then the commutator `⁅g, h⁆` fixes it:
`L (ω ⁅g, h⁆ x) = L x`. -/
theorem apply_commutatorElement_apply_of_eq_smul (ω : G →* X →L[R] X) {L : X → Y} {g h : G}
    {zg zh : K} (hg : ∀ x, L (ω g x) = zg • L x) (hh : ∀ x, L (ω h x) = zh • L x) (x : X) :
    L (ω ⁅g, h⁆ x) = L x := by
  have hinv (k : G) (y : X) : ω k (ω k⁻¹ y) = y := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  simp only [commutatorElement_def, map_mul, mul_apply_eq_comp, hg, hh]
  -- `z_g z_h L(ω(g⁻¹) ω(h⁻¹) x)`: each scalar cancels its inverse
  rw [smul_comm, ← hg, hinv, ← hh, hinv]

end MonoidHom
