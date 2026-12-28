/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.LineParahoric.Basic

import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Parahoric

/-!
# The stabiliser of a line modulo the maximal ideal is open

Let `K` be a valued field with valuation subring `𝒪`. The stabiliser
`HeckeRing.GLn.lineParahoric 𝒪 K i` of the line of `eᵢ` modulo the maximal ideal is a parahoric
subgroup, so it is open in `GL_ι(K)` (`TauCeti.isOpen_lineParahoric`).

This is `isOpen_lineStabilizer` in `src/Lib/Adelic/TraceFormula/LineStabiliser.lean` of
leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0, descended from
https://github.com/lsernau/grh-lean), stated here for any valued field.
-/

public section

namespace TauCeti

variable {K Γ₀ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
  [Fintype ι] [DecidableEq ι]

/-- The stabiliser of the line of `eᵢ` modulo the maximal ideal is open in `GL_ι(K)`. -/
theorem isOpen_lineParahoric (i : ι) :
    IsOpen (HeckeRing.GLn.lineParahoric (Valued.v (R := K)).valuationSubring K i :
      Set (GL ι K)) := by
  rw [HeckeRing.GLn.lineParahoric_def]
  exact isOpen_map_parahoricSubgroup _

end TauCeti
