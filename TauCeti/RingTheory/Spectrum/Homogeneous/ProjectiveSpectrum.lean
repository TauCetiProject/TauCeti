/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import TauCeti.RingTheory.Spectrum.Homogeneous.Basic
import Mathlib.RingTheory.GradedAlgebra.Radical

/-!
# The projective spectrum inside the homogeneous spectrum

Let `R` be a commutative ring graded by `ℕ`. Mathlib's `ProjectiveSpectrum` consists of the
homogeneous prime ideals that do not contain the irrelevant ideal. It is the open subspace of the
homogeneous spectrum of `R` of the points not containing the irrelevant ideal.

## Main declarations

* `TauCeti.HomogeneousSpectrum.isPrime_toIdeal`: for a commutative ring graded by a linearly
  ordered cancellative monoid, the points of the homogeneous spectrum are prime ideals.
* `TauCeti.HomogeneousSpectrum.ofProjectiveSpectrum`: the inclusion of the projective spectrum.
* `TauCeti.HomogeneousSpectrum.isOpenEmbedding_ofProjectiveSpectrum` and
  `TauCeti.HomogeneousSpectrum.range_ofProjectiveSpectrum`.
-/

public section

open Set SetLike Topology

namespace TauCeti.HomogeneousSpectrum

/-- For a commutative ring graded by a linearly ordered cancellative monoid, the points of the
homogeneous spectrum are prime ideals. -/
instance isPrime_toIdeal {ι σ R : Type*} [AddCommMonoid ι] [LinearOrder ι]
    [IsOrderedCancelAddMonoid ι] [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R] {𝒜 : ι → σ}
    [GradedRing 𝒜] (p : HomogeneousSpectrum 𝒜) : p.asHomogeneousIdeal.toIdeal.IsPrime :=
  Ideal.IsHomogeneous.isPrime_of_homogeneous_mem_or_mem p.asHomogeneousIdeal.isHomogeneous
    (mt HomogeneousIdeal.toIdeal_eq_top.1 p.ne_top) p.mem_or_mem

variable {σ R : Type*} [CommRing R] [SetLike σ R] [AddSubmonoidClass σ R] {𝒜 : ℕ → σ}
  [GradedRing 𝒜]

/-- The inclusion of the projective spectrum in the homogeneous spectrum. -/
def ofProjectiveSpectrum (p : ProjectiveSpectrum 𝒜) : HomogeneousSpectrum 𝒜 where
  asHomogeneousIdeal := p.asHomogeneousIdeal
  ne_top := mt HomogeneousIdeal.toIdeal_eq_top.2 p.isPrime.ne_top
  mem_or_mem _ _ := p.isPrime.mem_or_mem

@[simp]
theorem ofProjectiveSpectrum_asHomogeneousIdeal (p : ProjectiveSpectrum 𝒜) :
    (ofProjectiveSpectrum p).asHomogeneousIdeal = p.asHomogeneousIdeal := (rfl)

@[simp]
theorem preimage_ofProjectiveSpectrum_basicOpen (r : R) :
    ofProjectiveSpectrum ⁻¹' (basicOpen 𝒜 r : Set (HomogeneousSpectrum 𝒜)) =
      (ProjectiveSpectrum.basicOpen 𝒜 r : Set (ProjectiveSpectrum 𝒜)) := by
  ext; simp

variable (𝒜) in
/-- The points of the projective spectrum are the points of the homogeneous spectrum not containing
the irrelevant ideal. -/
theorem range_ofProjectiveSpectrum :
    range (ofProjectiveSpectrum : ProjectiveSpectrum 𝒜 → HomogeneousSpectrum 𝒜) =
      {p | ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ p.asHomogeneousIdeal} := by
  ext p
  refine ⟨?_, fun hp ↦ ⟨⟨p.asHomogeneousIdeal, p.isPrime_toIdeal, hp⟩, rfl⟩⟩
  rintro ⟨q, rfl⟩
  exact q.not_irrelevant_le

variable (𝒜) in
/-- The projective spectrum is an open subspace of the homogeneous spectrum. -/
theorem isOpenEmbedding_ofProjectiveSpectrum :
    IsOpenEmbedding (ofProjectiveSpectrum : ProjectiveSpectrum 𝒜 → HomogeneousSpectrum 𝒜) where
  eq_induced := by
    refine le_antisymm (Continuous.le_induced ?_) ?_
    · rw [(isTopologicalBasis_basicOpen 𝒜).continuous_iff]
      rintro _ ⟨r, -, rfl⟩
      simpa using (ProjectiveSpectrum.basicOpen 𝒜 r).isOpen
    · rw [(ProjectiveSpectrum.isTopologicalBasis_basic_opens 𝒜).eq_generateFrom]
      refine le_generateFrom ?_
      rintro _ ⟨r, rfl⟩
      exact ⟨basicOpen 𝒜 r, (basicOpen 𝒜 r).isOpen, preimage_ofProjectiveSpectrum_basicOpen r⟩
  injective p q h := by
    refine ProjectiveSpectrum.ext ?_
    simpa using congrArg asHomogeneousIdeal h
  isOpen_range := by
    rw [range_ofProjectiveSpectrum]
    have : {p : HomogeneousSpectrum 𝒜 | ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ p.asHomogeneousIdeal} =
        (zeroLocus 𝒜 (HomogeneousIdeal.irrelevant 𝒜 : Set R))ᶜ := by
      ext; simp
    exact this ▸ (isClosed_zeroLocus _).isOpen_compl

end TauCeti.HomogeneousSpectrum
