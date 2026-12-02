/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Basic
import TauCeti.LinearAlgebra.Charpoly.FinrankTwo

/-!
# Trace and determinant of a rank-two representation

Let `ρ` be a representation of a group `Γ` on a free module of rank two over a commutative ring
`A`, with trace `T g = tr (ρ g)` and determinant `δ g = det (ρ g)`. Then `δ` is multiplicative,
`T 1 = 2`, `T (g h) = T (h g)`, and

`δ g * T (g⁻¹ h) - T g * T h + T (g h) = 0`,

the trace of the Cayley–Hamilton identity of `ρ g` multiplied by `ρ (g⁻¹ h)`. These are the
identities that make `(T, δ)` a two-dimensional determinant on `Γ`.

## Main results

* `Representation.det_mul_trace_inv_mul_sub_trace_mul_trace_add_trace_mul_of_finrank_eq_two`:
  `δ g * T (g⁻¹ h) - T g * T h + T (g h) = 0`.
* `Representation.trace_one_of_finrank_eq_two`, `Representation.trace_mul_comm`,
  `Representation.det_mul`: `T 1 = 2`, `T (g h) = T (h g)`, `δ (g h) = δ g * δ h`.
-/

public section

open Module

namespace Representation

variable {A Γ M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

section Monoid

variable [Monoid Γ] (ρ : Representation A Γ M)

/-- The determinant `g ↦ det (ρ g)` of a representation is multiplicative. -/
theorem det_mul (g h : Γ) :
    LinearMap.det (ρ (g * h)) = LinearMap.det (ρ g) * LinearMap.det (ρ h) := by
  rw [ρ.map_mul, map_mul]

/-- The trace `g ↦ tr (ρ g)` of a representation is a class function: `T (g h) = T (h g)`. -/
theorem trace_mul_comm (g h : Γ) :
    LinearMap.trace A M (ρ (g * h)) = LinearMap.trace A M (ρ (h * g)) := by
  rw [ρ.map_mul, ρ.map_mul, LinearMap.trace_mul_comm]

/-- In rank two the trace of the identity is `2`. -/
theorem trace_one_of_finrank_eq_two [Module.Free A M] [Module.Finite A M]
    (hM : finrank A M = 2) : LinearMap.trace A M (ρ 1) = 2 := by
  rw [ρ.map_one, LinearMap.trace_one, hM, Nat.cast_ofNat]

end Monoid

variable [Group Γ] [Nontrivial A] [Module.Free A M] [Module.Finite A M]

/-- **The rank-two trace identity.** For a representation `ρ` of a group on a free module of rank
two, `det (ρ g) * tr (ρ (g⁻¹ h)) - tr (ρ g) * tr (ρ h) + tr (ρ (g h)) = 0`. -/
theorem det_mul_trace_inv_mul_sub_trace_mul_trace_add_trace_mul_of_finrank_eq_two
    (ρ : Representation A Γ M) (hM : finrank A M = 2) (g h : Γ) :
    LinearMap.det (ρ g) * LinearMap.trace A M (ρ (g⁻¹ * h)) -
        LinearMap.trace A M (ρ g) * LinearMap.trace A M (ρ h) +
      LinearMap.trace A M (ρ (g * h)) = 0 := by
  rw [ρ.map_mul, ρ.map_mul]
  exact LinearMap.det_mul_trace_mul_sub_trace_mul_trace_add_trace_mul_of_finrank_eq_two hM
    (by rw [← ρ.map_mul, inv_mul_cancel, ρ.map_one]) (ρ h)

end Representation
