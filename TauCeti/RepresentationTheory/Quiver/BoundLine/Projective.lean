/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Head
public import TauCeti.RepresentationTheory.Quiver.BoundLine.Coordinates

/-!
# The graded right projectives of the bound line

The projective at the first vertex agrees with its graded head because no
arrow ends there.

The projectives are the homogeneous ideals of the opposite algebra, using
`TauCeti.GradedModuleCat.ofIdeal`. See Assem, Simson and Skowroński, *Elements
of the Representation Theory of Associative Algebras I*, Chapter II, for the
description of vertex projectives by paths.

This adapts the unpublished draft `BoundThreeVertexProjectives` by the Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.BoundLine

open CategoryTheory Truncation

variable (k : Type*) [CommRing k]
local notation "P" => rightProjective k 2

/-- At the source the head projection already identifies the projective with its head. -/
def firstHeadIso : P first ≅ rightHead k 2 first :=
  have := isIso_rightHeadπ_of_isEmpty k 2 first
  asIso (rightHeadπ k 2 first)

/-- The identification of the first projective with its head uses the quotient projection. -/
@[simp] theorem firstHeadIso_hom : (firstHeadIso k).hom = rightHeadπ k 2 first := by
  rw [firstHeadIso, asIso_hom]

end TauCeti.PathAlgebra.BoundLine
