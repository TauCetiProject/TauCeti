/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.Topology.Algebra.Valued.Integer
import TauCeti.RingTheory.Huber.Normed

/-!
# The norm topology of a valuation ring is adic

Let `K` be a nonarchimedean normed field with valuation ring `𝒪[K]`. For every nonzero `π ∈ 𝒪[K]`
with `‖π‖ < 1` the norm topology of `𝒪[K]` is the `π`-adic topology. The valuation need
not be discrete; when it is, a uniformizer `π` gives the topology defined by the maximal ideal.

## Main results

* `Valued.integer.isAdic_span_singleton`: the topology of `𝒪[K]` is `π`-adic.
-/

public section

open Topology
open scoped NormedField

namespace Valued.integer

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **The norm topology of the valuation ring of a nonarchimedean field is `π`-adic** for every
nonzero `π` of norm less than one. -/
theorem isAdic_span_singleton {π : 𝒪[K]} (hπ : π ≠ 0) (hlt : ‖π‖ < 1) :
    IsAdic (Ideal.span {π}) := by
  refine Subring.isAdic_span_singleton_of_isOpen_of_isBounded _ (Valued.isOpen_integer K)
    ((TauCeti.Huber.isBounded_closedBall_zero (R := K) 1).subset fun x hx ↦ ?_)
    (TauCeti.Huber.isPseudoUniformizer_iff_norm_lt_one.2 ⟨by simpa using hπ, hlt⟩) π.property
  exact mem_closedBall_zero_iff.2 (mem_iff_norm_le_one.1 hx)

end Valued.integer
