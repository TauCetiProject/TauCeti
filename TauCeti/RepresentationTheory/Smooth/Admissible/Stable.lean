/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.Stable
public import TauCeti.RepresentationTheory.Smooth.Admissible
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Endomorphisms of the invariants of an admissible representation

Let `ρ` be an admissible representation over an artinian ring and `K` a compact open subgroup. Then
`V^K` has finite length, so by Fitting's lemma every endomorphism of `V^K`, for instance a double
coset operator, is stable (`Module.End.IsStable`).

## Main results

* `Representation.IsAdmissible.isStable_invariants`: every endomorphism of `V^K` is stable.
-/

public section

namespace Representation

variable {A G V : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V] [TopologicalSpace G]
  {ρ : Representation A G V} {K : Subgroup G}

/-- Over an artinian ring, every endomorphism of the invariants of an admissible representation
under a compact open subgroup is stable. -/
theorem IsAdmissible.isStable_invariants [IsArtinianRing A] [IsAdmissible ρ] [CompactSpace K]
    (hKo : IsOpen (K : Set G)) (T : Module.End A (invariants (ρ.comp K.subtype))) : T.IsStable := by
  have : Module.Finite A (invariants (ρ.comp K.subtype)) :=
    IsAdmissible.finite_invariants (ρ := ρ) ⟨K, hKo⟩ (isCompact_iff_compactSpace.2 ‹_›)
  exact Module.End.isStable_of_isArtinian_of_isNoetherian T

end Representation
