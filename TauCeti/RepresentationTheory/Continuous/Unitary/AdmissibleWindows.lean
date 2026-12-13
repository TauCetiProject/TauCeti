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
i.e. `u ∈ π.squareIntegrableVectors μ` (`ContRepresentation.squareIntegrableVectors`). These
admissible windows form the domain of the Duflo–Moore operator, without assuming unimodularity of
`G`.

* **One-coefficient criterion**
  (`ContRepresentation.IsTopologicallyIrreducible.mem_squareIntegrableVectors_of_memLp`): for a
  topologically irreducible unitary representation on a complex Hilbert space and a left-invariant
  measure `μ` on a group with measurable multiplication, if `⟪π(·) u, a⟫ ∈ L²(μ)` for a single
  nonzero signal `a`, then `π.coeffPMap μ u` has full domain, so `u` is admissible. The proof uses
  the closed graph space projection `LinearPMap.graphFst` (and its intertwining packaging
  `LinearPMap.graphFstIntertwiningMap` for `LinearPMap.graphSpaceRepresentation`) together with
  Schur's lemma (`ContRepresentation.IsTopologicallyIrreducible.exists_eq_smul_one`).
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
  let P := LinearPMap.graphFstIntertwiningMap heq
  let S : H →L[ℂ] H := P.toContinuousLinearMap ∘L (P.adjoint hGu hu).toContinuousLinearMap
  have hcomm (g : G) : π g * S = S * π g := by
    calc π g * S
        = (π g ∘L P.toContinuousLinearMap) ∘L (P.adjoint hGu hu).toContinuousLinearMap := rfl
      _ = (P.toContinuousLinearMap ∘L (π.coeffPMap μ u).graphSpaceRepresentation _ _ heq g) ∘L
            (P.adjoint hGu hu).toContinuousLinearMap := by rw [← P.isIntertwining' g]
      _ = P.toContinuousLinearMap ∘L
            ((π.coeffPMap μ u).graphSpaceRepresentation _ _ heq g ∘L
              (P.adjoint hGu hu).toContinuousLinearMap) := rfl
      _ = P.toContinuousLinearMap ∘L ((P.adjoint hGu hu).toContinuousLinearMap ∘L π g) := by
            rw [← (P.adjoint hGu hu).isIntertwining' g]
      _ = S * π g := rfl
  obtain ⟨c, hc⟩ := hirr.exists_eq_smul_one hu hcomm
  have hS (x : H) : P.toContinuousLinearMap (P.toContinuousLinearMap.adjoint x) = c • x := by
    simpa only [S, ContIntertwiningMap.toContinuousLinearMap_adjoint,
      ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self] using
      DFunLike.congr_fun hc x
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hcomp0 :
        P.toContinuousLinearMap.adjoint.adjoint ∘L P.toContinuousLinearMap.adjoint = 0 := by
      ext x
      simpa [ContinuousLinearMap.adjoint_adjoint] using hS x
    have hPadj0 : P.toContinuousLinearMap.adjoint = 0 :=
      ContinuousLinearMap.adjoint_comp_self_eq_zero_iff.1 hcomp0
    have hP0 : P.toContinuousLinearMap = 0 :=
      ContinuousLinearMap.adjoint.map_eq_zero_iff.1 hPadj0
    have ha0' : a = 0 := by
      simpa [P, LinearPMap.toContinuousLinearMap_graphFstIntertwiningMap,
        LinearPMap.graphFst_toGraphSpace] using
        DFunLike.congr_fun hP0
          ((π.coeffPMap μ u).toGraphSpace ⟨a, mem_coeffPMap_domain_iff.2 hsq⟩)
    exact ha₀ ha0'
  refine mem_squareIntegrableVectors_iff_coeffPMap_domain_eq_top.2 ?_
  rw [← LinearPMap.range_graphFst]
  refine LinearMap.range_eq_top.2 fun x ↦ ⟨c⁻¹ • P.toContinuousLinearMap.adjoint x, ?_⟩
  have hx : P.toContinuousLinearMap (c⁻¹ • P.toContinuousLinearMap.adjoint x) = x := by
    rw [map_smul, hS, inv_smul_smul₀ hc0]
  simpa only [P, LinearPMap.toContinuousLinearMap_graphFstIntertwiningMap,
    ContinuousLinearMap.coe_coe] using hx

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
