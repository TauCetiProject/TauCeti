/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.RepresentationTheory.DiscreteSeries.BumpFunctions

import TauCeti.Geometry.Lie.Subgroup.Units.Extension

/-!
# Smooth functions on `U(J)` are the smooth functions on a Lie group

Let `J` be a complex `n × n` matrix and `U(J) = Matrix.unitaryGroupOf J` the group of
the `g ∈ GL n ℂ` with `gᴴ * J * g = J`. The representation theory of `U(J)` is developed here for
the functions `Matrix.smoothUnitaryFunctions J V`, the restrictions to `U(J)` of the smooth
functions on `n × n` matrices. On the other hand `U(J)` is a closed subgroup of `GL n ℂ`, hence a
Lie group. This file shows that the two notions of smoothness agree on all functions when `J` is
invertible, so that `U(J)` is closed among the matrices, and on the functions with compact support
for every `J`.

The Lie group structure on `U(J)` is arbitrary, subject to having the subspace topology; the
closed-subgroup theorem provides one, `TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed` applied to
`Matrix.isClosed_unitaryGroupOf`.

## Main results

* `IsUnit.mem_smoothUnitaryFunctions_iff_contMDiff`: for invertible `J`, a function on `U(J)` lies
  in `Matrix.smoothUnitaryFunctions J V` if and only if it is smooth on the Lie group `U(J)`.
* `TauCeti.exists_bumps_coe_eq_iff`: a complex function on `U(J)` is a bump function,
  an element of `TauCeti.bumps J`, if and only if it is smooth on the Lie group `U(J)` and has
  compact support.
-/

public section

open Matrix
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [cs : ChartedSpace H (unitaryGroupOf J)] [lg : LieGroup I ∞ (unitaryGroupOf J)]

/-- For a function on `U(J)` with support closed among the matrices, membership in
`Matrix.smoothUnitaryFunctions J V` is smoothness on the Lie group `U(J)`. -/
private theorem _root_.IsClosed.mem_smoothUnitaryFunctions_iff_contMDiff
    {f : unitaryGroupOf J → V}
    (hf : IsClosed ((fun g : unitaryGroupOf J ↦ g.val.val) '' tsupport f)) :
    f ∈ smoothUnitaryFunctions J V ↔ ContMDiff I 𝓘(ℝ, V) ∞ f := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompact_manifold (unitaryGroupOf J) I
  -- The topology of the operator norm on matrices is the entrywise one by definition, but not
  -- reducibly, so the instances on `U(J)` are given explicitly.
  refine Iff.trans ⟨?_, ?_⟩ (@Subgroup.exists_contDiff_extension_iff_contMDiff (Matrix n n ℂ)
    _ _ _ V _ _ E _ _ _ H _ (unitaryGroupOf J) I cs lg ⊤ f hf)
  · rintro ⟨F, rfl⟩
    exact ⟨F, smoothMatrixFunctions.mem_iff.1 F.property, fun g ↦
      (smoothMatrixFunctions.restrictUnitary_apply F g).symm⟩
  · rintro ⟨F, hF, hFf⟩
    exact ⟨⟨F, smoothMatrixFunctions.mem_iff.2 hF⟩, funext fun g ↦
      (smoothMatrixFunctions.restrictUnitary_apply _ g).trans (hFf g)⟩

/-- **Smoothness on `U(J)`.** For invertible `J`, a function on `U(J)` is the restriction of a
smooth function on matrices if and only if it is smooth on the Lie group `U(J)`, for every Lie group
structure on `U(J)` with its subspace topology. For `J = 0` the group is `GL n ℂ`, and a smooth
function on it need not extend to all matrices; see `TauCeti.exists_bumps_coe_eq_iff` for the
functions with compact support, where `J` is arbitrary. -/
theorem _root_.IsUnit.mem_smoothUnitaryFunctions_iff_contMDiff (hJ : IsUnit J)
    {f : unitaryGroupOf J → V} :
    f ∈ smoothUnitaryFunctions J V ↔ ContMDiff I 𝓘(ℝ, V) ∞ f :=
  ((unitaryGroupOf.isClosedEmbedding_val hJ).isClosedMap _
    (isClosed_tsupport f)).mem_smoothUnitaryFunctions_iff_contMDiff

/-- **Bump functions on `U(J)`.** For every complex matrix `J`, a complex function on `U(J)` is an
element of `TauCeti.bumps J` if and only if it is smooth on the Lie group `U(J)` and has compact
support, for every Lie group structure on `U(J)` with its subspace topology. -/
theorem exists_bumps_coe_eq_iff {f : unitaryGroupOf J → ℂ} :
    (∃ β : bumps J, β.val.val = f) ↔ ContMDiff I 𝓘(ℝ, ℂ) ∞ f ∧ HasCompactSupport f := by
  have h (hc : HasCompactSupport f) :=
    (hc.isCompact.image unitaryGroupOf.continuous_val).isClosed
      |>.mem_smoothUnitaryFunctions_iff_contMDiff (I := I)
  constructor
  · rintro ⟨β, rfl⟩
    have hc := mem_bumps_iff.1 β.property
    exact ⟨(h hc).1 β.val.property, hc⟩
  · rintro ⟨hf, hc⟩
    exact ⟨⟨⟨f, (h hc).2 hf⟩, mem_bumps_iff.2 hc⟩, rfl⟩

end TauCeti
