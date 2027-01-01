/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.NoSmallSubgroups
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Normed

/-!
# Small subgroups of general linear groups

The matrices over a normed ring form a normed ring for the operator norm, so the group `GLₙ(A)` of
its units has no small subgroups if the norm of `A` is homogeneous under integer scalar
multiplication, as for `A = ℝ` or `A = ℂ`. The norm is only used in the proof: the statement
concerns the usual topology on `GLₙ(A)`.

This is kept apart from `TauCeti.Topology.Algebra.Group.NoSmallSubgroups`, which is widely
imported, so that importing the latter does not bring in matrices.

## Main results

* `TauCeti.hasNoSmallSubgroups_generalLinearGroup`: `GLₙ(A)` has no small subgroups.

## References

* T. Tao, *Hilbert's Fifth Problem and Related Topics*, AMS GSM 153 (2014), §1.2.
-/

public section

namespace TauCeti

open scoped Matrix.Norms.Operator in
/-- The general linear group over a normed ring with integer norm homogeneity, such as
`ℝ` or `ℂ`, has no small subgroups. -/
theorem hasNoSmallSubgroups_generalLinearGroup (n A : Type*) [Fintype n] [DecidableEq n]
    [NormedRing A] [NormSMulClass ℤ A] :
    HasNoSmallSubgroups (Matrix.GeneralLinearGroup n A) :=
  hasNoSmallSubgroups_units (Matrix n n A)

end TauCeti
