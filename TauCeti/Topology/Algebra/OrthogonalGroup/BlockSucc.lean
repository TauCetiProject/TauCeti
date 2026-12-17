/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.BlockSucc
public import TauCeti.Topology.Instances.Matrix.BlockSucc
import Mathlib.Topology.LocalAtTarget

/-!
# Closed embeddings in the orthogonal towers

The stabilization homomorphisms for the orthogonal and special orthogonal groups
are closed embeddings for the entrywise topology. In particular the real towers
used to form the stable groups have closed bonding maps, including at rank zero.
-/

public section

open Matrix Topology

namespace TauCeti

variable (R : Type*) [CommRing R] [TopologicalSpace R] [T1Space R] (n : ℕ)

/-- The inclusion of the orthogonal group fixing the last coordinate is a closed embedding. -/
theorem isClosedEmbedding_orthogonalBlockSucc :
    IsClosedEmbedding (orthogonalBlockSucc R n) := by
  have h : (orthogonalGroup (Fin n) R).carrier =
      blockSucc ⁻¹' (orthogonalGroup (Fin (n + 1)) R).carrier := by
    ext M
    simp
  convert (isClosedEmbedding_blockSucc.restrictPreimage
    (orthogonalGroup (Fin (n + 1)) R).carrier).comp
      (Homeomorph.setCongr h).isClosedEmbedding using 1
  exact funext fun g ↦ Subtype.ext (coe_orthogonalBlockSucc R n g)

/-- The inclusion of the special orthogonal group fixing the last coordinate is a closed
embedding. -/
theorem isClosedEmbedding_specialOrthogonalBlockSucc :
    IsClosedEmbedding (specialOrthogonalBlockSucc R n) := by
  have h : (specialOrthogonalGroup (Fin n) R).carrier =
      blockSucc ⁻¹' (specialOrthogonalGroup (Fin (n + 1)) R).carrier := by
    ext M
    simp
  convert (isClosedEmbedding_blockSucc.restrictPreimage
    (specialOrthogonalGroup (Fin (n + 1)) R).carrier).comp
      (Homeomorph.setCongr h).isClosedEmbedding using 1
  exact funext fun g ↦ Subtype.ext (coe_specialOrthogonalBlockSucc R n g)

end TauCeti
