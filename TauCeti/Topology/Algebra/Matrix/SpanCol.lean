/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix

import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Openness and compactness of column spans over a subalgebra

Let `S` be a subalgebra of a topological commutative semiring `A`. The `S`-span of the columns of
a matrix `M` over `A` is the image of `Sⁿ` under `M`, so it is compact when `S` is; the `S`-span
of the columns of `w ∈ GL_n(A)` is the preimage of `Sⁿ` under `w⁻¹`, so it is open when `S` is.
For the integral finite adeles `S = Ô` in `A = 𝔸_f` these say that the lattices `w Ôⁿ` are
compact open.

## Main results

* `Matrix.isCompact_span_col`: the `S`-span of the columns of a matrix with finitely many columns
  is compact when `S` is.
* `Matrix.GeneralLinearGroup.isOpen_span_col`: the `S`-span of the columns of `w ∈ GL_n(A)` is
  open when `S` is.
-/

public section

namespace Matrix

variable {T A : Type*} [CommSemiring T] [CommSemiring A] [Algebra T A] [TopologicalSpace A]
  [IsTopologicalSemiring A] {S : Subalgebra T A}

/-- The `S`-span of the columns of a matrix with finitely many columns is compact when `S` is
compact. -/
theorem isCompact_span_col (hS : IsCompact (S : Set A)) {m o : Type*} [Finite o]
    (M : Matrix m o A) : IsCompact (Submodule.span S (Set.range M.col) : Set (m → A)) := by
  have := Fintype.ofFinite o
  rw [coe_span_col_eq_image]
  exact (isCompact_univ_pi fun _ ↦ hS).image (continuous_const.matrix_mulVec continuous_id)

/-- The `S`-span of the columns of `w ∈ GL_n(A)` is open when `S` is open. -/
theorem GeneralLinearGroup.isOpen_span_col (hS : IsOpen (S : Set A)) {o : Type*} [Fintype o]
    [DecidableEq o] (w : GL o A) :
    IsOpen (Submodule.span S (Set.range (w : Matrix o o A).col) : Set (o → A)) := by
  rw [coe_span_col_eq_preimage]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ hS).preimage
    (continuous_const.matrix_mulVec continuous_id)

end Matrix
