/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.MvPolynomial.Conjugation
public import TauCeti.RingTheory.MvPolynomial.Evaluation.DeterminantTests
public import TauCeti.Algebra.Group.Units.Conjugation
import TauCeti.LinearAlgebra.FiniteDimensional.Stabilizer
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# A determinant test for a subspace stabilizer

For each linear retraction onto a subspace `D` of the matrix algebra,
take the projected determinant of scaled conjugation. The points where
all these tests converge along the backward orbit form an algebraic set.
If `ρ s` preserves `D`, this set is stable under right multiplication by
elements that preserve `D`. On the forward contraction group the test
detects exactly those elements.

The construction uses the degree bound for `LinearMap.blockDet` applied to
`detConjLinear`. It gives the algebraic set used in the opposite subgroup
argument of Margulis and Tomanov, *Invariant measures for actions of
unipotent groups over local fields on homogeneous spaces*, Invent. Math. 116
(1994), §10.5, Step 2.
-/

public section

open Filter LinearMap Matrix Set Topology
open ContinuousMulEquiv (contractingSubgroup)
open TauCeti.ContinuousAut (conj)

namespace TauCeti

variable {G ι K : Type*} [Fintype ι] [DecidableEq ι]

section Ring

variable [CommRing K]

private theorem blockDet_mem_matrixCoordinates [MulOne G] (ρ : G →* GeneralLinearGroup ι K)
    {D : Submodule K (Matrix ι ι K)} (π : Matrix ι ι K →ₗ[K] D) :
    (fun g ↦ blockDet π (detConjLinear (ρ g))) ∈
      polynomialsDegLEVia (matrixCoordinates ρ) (determinantTestDegree ι) := by
  rw [← Nat.mul_one (determinantTestDegree ι)]
  refine comp_mem_polynomialsDegLEVia
    (InvariantDeterminants.blockDet_detConjLinear_mem_polynomialsDegLEVia π) ρ ?_
  intro i
  simpa only [matrixCoordinates_def] using
    coord_mem_polynomialsDegLEVia (c := matrixCoordinates ρ) i

variable [Group G] [TopologicalSpace K] {ρ : G →* GeneralLinearGroup ι K}
  {s x : G} {D : Submodule K (Matrix ι ι K)}

/-- The points where all projected determinants converge along backward conjugation. -/
noncomputable def determinantLimits (ρ : G →* GeneralLinearGroup ι K) (s : G)
    (D : Submodule K (Matrix ι ι K)) : Set G :=
  ⋂ π : Matrix ι ι K →ₗ[K] D, ⋂ (_ : π.comp D.subtype = LinearMap.id),
    backwardLimits s (fun g ↦ blockDet π (detConjLinear (ρ g)))

theorem determinantLimits_def (ρ : G →* GeneralLinearGroup ι K) (s : G)
    (D : Submodule K (Matrix ι ι K)) :
    determinantLimits ρ s D =
      ⋂ π : Matrix ι ι K →ₗ[K] D, ⋂ (_ : π.comp D.subtype = LinearMap.id),
        backwardLimits s (fun g ↦ blockDet π (detConjLinear (ρ g))) := (rfl)

theorem mem_determinantLimits_iff :
    x ∈ determinantLimits ρ s D ↔ ∀ π : Matrix ι ι K →ₗ[K] D, π.comp D.subtype = LinearMap.id →
      x ∈ backwardLimits s (fun g ↦ blockDet π (detConjLinear (ρ g))) := by
  simp only [determinantLimits_def, mem_iInter]

@[simp] theorem one_mem_determinantLimits (ρ : G →* GeneralLinearGroup ι K) (s : G)
    (D : Submodule K (Matrix ι ι K)) : 1 ∈ determinantLimits ρ s D :=
  mem_determinantLimits_iff.mpr fun _ _ ↦ one_mem_backwardLimits _ _

/-- A matrix limit of the backward orbit suffices for every projected determinant test. -/
theorem mem_determinantLimits_of_tendsto [IsTopologicalRing K] {z : Matrix ι ι K}
    (hz : Tendsto (fun n : ℕ ↦ (ρ ((s ^ n)⁻¹ * x * s ^ n)).val) atTop (𝓝 z)) :
    x ∈ determinantLimits ρ s D :=
  mem_determinantLimits_iff.mpr fun π _ ↦
    mem_backwardLimits_of_tendsto (blockDet_mem_matrixCoordinates ρ π) hz

/-- Right multiplication by a stabilizer element preserves the limit tests
when the conjugating element also stabilizes the subspace. -/
theorem mul_mem_determinantLimits [SeparatelyContinuousMul K]
    (hs : ρ s ∈ D.conjStabilizer) {b k : G}
    (hb : b ∈ determinantLimits ρ s D) (hk : ρ k ∈ D.conjStabilizer) :
    b * k ∈ determinantLimits ρ s D := by
  refine mem_determinantLimits_iff.mpr fun π hπ ↦ mem_backwardLimits_iff.mpr ?_
  have hm {g : GeneralLinearGroup ι K} (hg : g ∈ D.conjStabilizer) :
      ∀ x ∈ D, detConjLinear g x ∈ D :=
    fun x hx ↦ detConjLinear_mem_iff.mpr ((Submodule.mem_conjStabilizer_iff.mp hg).1 x hx)
  obtain ⟨a, ha⟩ := mem_backwardLimits_iff.mp (mem_determinantLimits_iff.mp hb π hπ)
  refine ⟨_, (ha.const_mul (LinearMap.det ((detConjLinear (ρ k)).restrict (hm hk)))).congr' ?_⟩
  apply Eventually.of_forall
  intro n
  have ht : ρ (s ^ n) ∈ D.conjStabilizer := by rw [map_pow]; exact pow_mem hs n
  simp only [← mul_assoc, map_mul ρ, map_mul detConjLinear]
  exact (blockDet_mul_mul_of_mapsTo π _ (hm hk) (hm ht)).symm

end Ring

variable [Group G] [Field K] [TopologicalSpace K] {ρ : G →* GeneralLinearGroup ι K}
  {s : G} {D : Submodule K (Matrix ι ι K)}

/-- The simultaneous determinant test is algebraic in matrix coordinates. -/
theorem isAlgebraicSet_determinantLimits [ContinuousAdd K] [ContinuousConstSMul K K]
    (ρ : G →* GeneralLinearGroup ι K) (s : G) (D : Submodule K (Matrix ι ι K)) :
    IsAlgebraicSet (matrixCoordinates ρ) (determinantLimits ρ s D) := by
  rw [determinantLimits_def]
  exact isAlgebraicSet_iInter fun π ↦ isAlgebraicSet_iInter fun _ ↦
    isAlgebraicSet_backwardLimits (blockDet_mem_matrixCoordinates ρ π) s

variable [IsTopologicalRing K] [T2Space K] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A contracting element that passes the tests preserves the subspace.
The conjugating element need not preserve it. -/
theorem mem_conjStabilizer_of_mem_determinantLimits (hρ : Continuous ρ) {w : G}
    (hw : w ∈ contractingSubgroup (conj s)) (h : w ∈ determinantLimits ρ s D) :
    ρ w ∈ D.conjStabilizer := by
  have hm : ∀ x ∈ D, detConjLinear (ρ w) x ∈ D := by
    apply mapsTo_of_forall_blockDet_ne_zero
    intro π hπ
    have hf := blockDet_mem_matrixCoordinates ρ π
    obtain ⟨p, _, hp⟩ := mem_polynomialsDegLEVia_iff.mp hf
    have hc : Continuous (fun g ↦ blockDet π (detConjLinear (ρ g))) :=
      ((MvPolynomial.continuous_eval p).comp (continuous_matrixCoordinates hρ)).congr fun x ↦ hp x
    have he := eq_apply_one_of_mem_backwardLimits hf hc.continuousAt hw
      (mem_determinantLimits_iff.mp h π hπ)
    rw [map_one, map_one, blockDet_one π hπ] at he
    exact he ▸ one_ne_zero
  rw [Submodule.mem_conjStabilizer_iff_toConjAct, Submodule.mem_stabilizer_iff_forall_smul_mem]
  intro x hx
  rw [← Units.conjLinear_eq_smul K]
  exact detConjLinear_mem_iff.mp (hm x hx)

/-- On the contraction group, convergence of all projected determinants
is equivalent to preservation of the subspace by conjugation. -/
theorem contracting_inter_determinantLimits (hρ : Continuous ρ) (hs : ρ s ∈ D.conjStabilizer) :
    (contractingSubgroup (conj s) : Set G) ∩ determinantLimits ρ s D =
      (contractingSubgroup (conj s) : Set G) ∩ ρ ⁻¹' (D.conjStabilizer : Set _) := by
  ext w
  constructor
  · rintro ⟨hw, h⟩
    exact ⟨hw, mem_conjStabilizer_of_mem_determinantLimits hρ hw h⟩
  · rintro ⟨hw, hk⟩
    refine ⟨hw, ?_⟩
    simpa only [one_mul] using
      mul_mem_determinantLimits hs (one_mem_determinantLimits ρ s D) (k := w) hk

end TauCeti
