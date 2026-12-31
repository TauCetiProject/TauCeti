/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.LSPath.PLPath

/-!
# Piecewise linear paths with integral endpoint

Let `V` be a vector space over an ordered field, and let `r : X → V` be a map which preserves `0`
and `+`, for example the inclusion of a lattice of weights. The piecewise linear paths in `V` with
endpoint in `r(X)` form a submonoid under concatenation. Only the endpoint is restricted: the
vertices of the path can be anywhere in `V`.

## Main definitions

* `TauCeti.PLPath.integralEndpointPaths`: the monoid of paths with endpoint in the image of `r`.
* `TauCeti.PLPath.latticeStraight`: the straight path to an element of the image of `r`.

## References

* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. 142 (1995), §1.
-/

public section

namespace TauCeti.PLPath

variable {𝕜 X V : Type*} [Field 𝕜] [PartialOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddZero X]
  [AddCommGroup V] [Module 𝕜 V]

variable (𝕜) in
/-- The monoid of piecewise linear paths whose endpoint is in the image of `r`, under
concatenation. -/
def integralEndpointPaths (r : X →+ V) : Submonoid (PLPath 𝕜 V) where
  carrier := {π | π.endpoint ∈ Set.range r}
  one_mem' := ⟨0, by rw [map_zero, endpoint_one]⟩
  mul_mem' := by
    rintro π π' ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [map_add, hx, hy, endpoint_mul]⟩

@[simp]
theorem mem_integralEndpointPaths {r : X →+ V} {π : PLPath 𝕜 V} :
    π ∈ integralEndpointPaths 𝕜 r ↔ ∃ x, r x = π.endpoint :=
  Iff.rfl

variable (𝕜) in
/-- The straight path from `0` to `r x`, as an element of the monoid of paths with endpoint in the
image of `r`. -/
noncomputable def latticeStraight (r : X →+ V) (x : X) : integralEndpointPaths 𝕜 r :=
  ⟨straight 𝕜 (r x), mem_integralEndpointPaths.2 ⟨x, (endpoint_straight _).symm⟩⟩

@[simp]
theorem val_latticeStraight (r : X →+ V) (x : X) :
    (latticeStraight 𝕜 r x).val = straight 𝕜 (r x) := (rfl)

/-- The straight path to `r 0` is the constant path. -/
@[simp]
theorem latticeStraight_zero (r : X →+ V) : latticeStraight 𝕜 r 0 = 1 :=
  Subtype.ext (by simp)

end TauCeti.PLPath
