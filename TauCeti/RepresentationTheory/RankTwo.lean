/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Basic
import TauCeti.LinearAlgebra.Charpoly.Finrank.Two

/-!
# Trace and determinant of a rank-two representation

Let `ρ` be a representation of a group `Γ` on a free module of rank two over a commutative ring
`A`, with trace `T g = tr (ρ g)` and determinant `δ g = det (ρ g)`. Then

`δ g * T (g⁻¹ h) - T g * T h + T (g h) = 0`,

the trace of the Cayley–Hamilton identity of `ρ g` multiplied by `ρ (g⁻¹ h)`. Together with the
multiplicativity of `δ` (the determinant character `Representation.detChar`), `T 1 = 2`
(`LinearMap.trace_one`) and `T (g h) = T (h g)` (`LinearMap.trace_mul_comm`), these are the
identities that make `(T, δ)` a two-dimensional determinant on `Γ`.

## Main results

* `Representation.det_mul_trace_inv_mul_sub_trace_mul_trace_add_trace_mul_of_finrank_eq_two`:
  `δ g * T (g⁻¹ h) - T g * T h + T (g h) = 0`.

## References

* G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, arXiv:0809.0415v2, Lemma 1.9, p. 11.
-/

public section

open Module

namespace Representation

variable {A Γ M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Group Γ] [Nontrivial A] [Module.Free A M] [Module.Finite A M]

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
