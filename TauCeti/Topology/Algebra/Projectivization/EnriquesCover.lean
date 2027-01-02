/-
Copyright (c) 2026 JC Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JC Guu
-/
module

public import TauCeti.LinearAlgebra.Projectivization.EnriquesCover
public import TauCeti.Topology.Algebra.Projectivization.ZeroLocus

/-!
# Topology of the Enriques three-quadric zero set

The common zero set `TauCeti.enriquesZeroSet` of the three diagonal quadrics in native complex
projective five-space is closed. Its inclusion is therefore a closed embedding, and the zero set is
compact.

## Main results

* `TauCeti.isClosedEmbedding_subtypeVal_enriquesZeroSet`: the inclusion of the zero set is a
  closed embedding.
* `TauCeti.compactSpace_enriquesZeroSet`: the zero set is compact.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace TauCeti

/-- The inclusion `ContinuousMap.subtypeVal enriquesZeroSet` of the common zero set of the
native three quadrics in projective five-space is a closed embedding, by projective zero-locus
closedness; no zero-locus atlas or intrinsic normal identification is assumed. -/
theorem isClosedEmbedding_subtypeVal_enriquesZeroSet :
    Topology.IsClosedEmbedding (ContinuousMap.subtypeVal enriquesZeroSet) := by
  have h : IsClosed enriquesZeroSet := by
    rw [enriquesZeroSet_eq]
    exact isClosed_complexProjectiveZeroLocus enriquesQuadric
  exact h.isClosedEmbedding_subtypeVal

/-- The actual native three-quadric zero set is compact, as a projective zero locus. -/
instance compactSpace_enriquesZeroSet : CompactSpace enriquesZeroSet := by
  rw [enriquesZeroSet_eq]
  exact inferInstanceAs (CompactSpace (complexProjectiveZeroLocus enriquesQuadric))

end TauCeti
