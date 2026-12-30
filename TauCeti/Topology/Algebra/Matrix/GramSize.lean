/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GramSize.Basic
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# Compactness of bounded-size matrices and unitary-group subsets

Given a `TauCeti.GramSize` `S` for a Gram matrix `J` whose scalar sets `S.ofSize j` are compact,
the matrices of size `j` form a compact set (`TauCeti.GramSize.isCompact_matsOfSize`). Over a
Hausdorff commutative topological ring with continuous star and for invertible `J`, the coercion
from `Matrix.unitaryGroupOf J` to matrices is a closed embedding, so the elements of
`unitaryGroupOf J` whose matrices have size `j` also form a compact set
(`TauCeti.GramSize.isCompact_setOf_mem_matsOfSize`).

## Main results

* `TauCeti.GramSize.isCompact_matsOfSize`: if `S.ofSize j` is compact, then `S.matsOfSize j` is
  compact.
* `TauCeti.GramSize.isCompact_setOf_mem_matsOfSize`: if `J` is invertible and `S.ofSize j` is
  compact, then the elements of `unitaryGroupOf J` whose matrices lie in `S.matsOfSize j` form a
  compact set.
-/

public section

open Matrix

namespace TauCeti.GramSize

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [StarRing A]
  {J : Matrix ι ι A} (S : GramSize J)

/-- If the numbers of size `j` form a compact set, then the matrices of size `j` form a compact
set. -/
theorem isCompact_matsOfSize [TopologicalSpace A] {n n' : Type*} {j : ℕ}
    (h : IsCompact (S.ofSize j)) :
    IsCompact (S.matsOfSize j : Set (Matrix n n' A)) := by
  have h_eq : (S.matsOfSize j : Set (Matrix n n' A)) = (S.ofSize j).matrix :=
    Set.ext fun _ ↦ S.mem_matsOfSize.trans Set.mem_matrix.symm
  exact h_eq ▸ h.matrix

/-- If `J` is invertible and the numbers of size `j` form a compact set, then the elements of
`unitaryGroupOf J` whose matrices have size `j` form a compact set. -/
theorem isCompact_setOf_mem_matsOfSize [TopologicalSpace A] [IsTopologicalRing A]
    [ContinuousStar A] [T2Space A] (hJ : IsUnit J) {j : ℕ} (h : IsCompact (S.ofSize j)) :
    IsCompact {y : unitaryGroupOf J | ((y : GL ι A) : Matrix ι ι A) ∈ S.matsOfSize j} :=
  (unitaryGroupOf.isClosedEmbedding_val hJ).isCompact_preimage (S.isCompact_matsOfSize h)

end TauCeti.GramSize
