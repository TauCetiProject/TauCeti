/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic

/-!
# Admissible windows for square-integrable representations

Let `π` be a unitary representation of a group `G` on a Hilbert space `V`, and let `μ` be a
left-invariant measure on `G` (in practice a regular left Haar measure on a locally compact group).
A window `u : V` is *admissible* when `g ↦ ⟪π g u, a⟫` belongs to `L²(μ)` for every signal `a : V`,
i.e. `u ∈ π.squareIntegrableVectors μ` (`ContRepresentation.squareIntegrableVectors`). For a
strongly continuous, topologically irreducible, square-integrable unitary representation on a
complex Hilbert space with a regular left Haar measure, these admissible windows form the domain of
the Duflo–Moore operator, without assuming unimodularity of `G`.

* **One-coefficient criterion**
  (`ContRepresentation.IsTopologicallyIrreducible.mem_squareIntegrableVectors_of_memLp`): for a
  topologically irreducible unitary representation on a complex Hilbert space and a left-invariant
  measure `μ` on a group with measurable multiplication, if `⟪π(·) u, a⟫ ∈ L²(μ)` for a single
  nonzero signal `a`, then `π.coeffPMap μ u` has full domain, so `u` is admissible. The proof uses
  the closed graph space projection `LinearPMap.graphFst` (and its intertwining packaging
  `LinearPMap.graphFstIntertwiningMap` for `LinearPMap.graphSpaceRepresentation`) together with
  Schur's lemma for intertwining maps
  (`ContRepresentation.IsTopologicallyIrreducible.surjective_of_ne_zero`).
* **Density from a single nonzero matrix coefficient**
  (`ContRepresentation.IsTopologicallyIrreducible.dense_squareIntegrableVectors_of_memLp`):
  combining the one-coefficient criterion with right-translation rescaling by the modular character
  (`MeasureTheory.Measure.map_right_mul_eq_modularCharacter_smul_of_regular`), if a topologically
  irreducible unitary representation on a complex Hilbert space has a single nonzero square
  integrable matrix coefficient for a regular left Haar measure `μ` on a locally compact group,
  then `π.squareIntegrableVectors μ` is dense in `H`.

## Main statements

* `ContRepresentation.IsTopologicallyIrreducible.mem_squareIntegrableVectors_of_memLp`: the
  one-coefficient criterion for admissibility.
* `IsTopologicallyIrreducible.dense_squareIntegrableVectors_of_memLp_of_forall_map_mul_right_le`:
  density of the admissible windows from a single nonzero square-integrable matrix coefficient when
  right translations rescale `μ` by finite scalars.
* `ContRepresentation.IsTopologicallyIrreducible.dense_squareIntegrableVectors_of_memLp`: density
  of the admissible windows from a single nonzero square-integrable matrix coefficient for a
  regular left Haar measure.

## References

* M. Duflo and C. C. Moore, *On the regular representation of a nonunimodular locally compact
  group*, J. Funct. Anal. 21 (1976), 209–243, Theorem 3.
* H. Führ, *Abstract Harmonic Analysis of Continuous Wavelet Transforms*, Lecture Notes in
  Mathematics 1863, Springer (2005), §2.4.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace ContRepresentation

section Complex

variable {G H : Type*} [Group G] [MeasurableSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : ContRepresentation ℂ G H} {μ : Measure G}

namespace IsTopologicallyIrreducible

/-- **One-coefficient criterion for admissible windows.** Let `π` be a topologically irreducible
unitary representation on a complex Hilbert space and `μ` a left-invariant measure on a group `G`
with measurable multiplication. If `g ↦ ⟪π g u, a⟫` is square integrable for a single nonzero
signal `a`, then `u` is admissible (`u ∈ π.squareIntegrableVectors μ`). -/
theorem mem_squareIntegrableVectors_of_memLp [MeasurableMul G] [μ.IsMulLeftInvariant]
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) {u a : H} (ha₀ : a ≠ 0)
    (hsq : MemLp (fun g ↦ ⟪π g u, a⟫_ℂ) 2 μ) :
    u ∈ π.squareIntegrableVectors μ := by
  have : CompleteSpace (π.coeffPMap μ u).graphSpace :=
    (isClosed_coeffPMap (π := π) (μ := μ) u).completeSpace_graphSpace
  have heq := hu.isEquivariant_coeffPMap (μ := μ) u
  have hGu := LinearPMap.isUnitary_graphSpaceRepresentation heq hu μ.isUnitary_leftRegular
  have hP : LinearPMap.graphFstIntertwiningMap heq ≠ 0 := fun h ↦ ha₀ <| by
    simpa using DFunLike.congr_fun h
      ((π.coeffPMap μ u).toGraphSpace ⟨a, mem_coeffPMap_domain_iff.2 hsq⟩)
  refine mem_squareIntegrableVectors_iff_coeffPMap_domain_eq_top.2 ?_
  rw [← LinearPMap.range_graphFst]
  refine LinearMap.range_eq_top.2 fun x ↦ ?_
  obtain ⟨z, hz⟩ := hirr.surjective_of_ne_zero hGu hu hP x
  exact ⟨z, by rw [ContinuousLinearMap.coe_coe, LinearPMap.graphFst_apply, ← hz,
    LinearPMap.graphFstIntertwiningMap_apply]⟩

/-- If a topologically irreducible unitary representation on a complex Hilbert space has a single
nonzero matrix coefficient `⟪π(·) u, a⟫` in `L²(μ)` with `u ≠ 0` and `a ≠ 0`, for a left-invariant
measure `μ` on a group with measurable multiplication whose right translations rescale `μ` by
finite scalars, then the admissible windows form a dense subspace. -/
theorem dense_squareIntegrableVectors_of_memLp_of_forall_map_mul_right_le [MeasurableMul G]
    [μ.IsMulLeftInvariant]
    (hμ : ∀ h : G, ∃ c : ℝ≥0, Measure.map (· * h) μ ≤ (c : ℝ≥0∞) • μ)
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) {u a : H} (hu₀ : u ≠ 0)
    (ha₀ : a ≠ 0) (hsq : MemLp (fun g ↦ ⟪π g u, a⟫_ℂ) 2 μ) :
    Dense (π.squareIntegrableVectors μ : Set H) :=
  hirr.dense_squareIntegrableVectors_of_forall_map_mul_right_le hμ hu₀
    (hirr.mem_squareIntegrableVectors_of_memLp hu ha₀ hsq)

/-- If a topologically irreducible unitary representation on a complex Hilbert space has a single
nonzero matrix coefficient `⟪π(·) u, a⟫` in `L²(μ)` with `u ≠ 0` and `a ≠ 0`, for a regular left
Haar measure `μ` on a locally compact group, then the admissible windows form a dense subspace. -/
theorem dense_squareIntegrableVectors_of_memLp [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [BorelSpace G] [μ.IsHaarMeasure] [μ.Regular]
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) {u a : H} (hu₀ : u ≠ 0)
    (ha₀ : a ≠ 0) (hsq : MemLp (fun g ↦ ⟪π g u, a⟫_ℂ) 2 μ) :
    Dense (π.squareIntegrableVectors μ : Set H) :=
  hirr.dense_squareIntegrableVectors hu₀ (hirr.mem_squareIntegrableVectors_of_memLp hu ha₀ hsq)

end IsTopologicallyIrreducible

end Complex

end ContRepresentation
