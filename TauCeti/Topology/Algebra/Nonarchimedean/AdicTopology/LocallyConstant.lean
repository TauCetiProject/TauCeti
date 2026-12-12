/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic

/-!
# Adic continuity as local constancy modulo the powers of the ideal

The `I`-adic topology on a commutative ring `R` is the initial topology of the quotient maps to
the discrete rings `R ⧸ I ^ (m + 1)` (`Ideal.adicTopology_eq_iInf_induced`). A map from a
topological space to `R` is therefore continuous for the `I`-adic topology exactly when each of
its reductions modulo `I ^ (m + 1)` is locally constant. This turns a continuity statement about a
ring that carries no topology instance into conditions that mention no topology on `R` at all,
which is how continuity is expressed for coefficient rings of deformation problems.

The same holds entrywise for families of invertible matrices: the entries of a family in `GL n R`
are all `I`-adically continuous exactly when its reductions in `GL n (R ⧸ I ^ (m + 1))` are
locally constant.

## Main results

* `Ideal.continuous_adicTopology_iff_forall_isLocallyConstant`: continuity for the `I`-adic
  topology is local constancy modulo every `I ^ (m + 1)`.
* `IsAdic.continuous_iff_forall_isLocallyConstant`: the same for a ring whose topology is
  `I`-adic.
* `Matrix.GeneralLinearGroup.forall_continuous_adicTopology_apply_iff`: the version for families
  of invertible matrices.
-/

public section

open Matrix
open scoped Topology

variable {X R : Type*} [TopologicalSpace X] [CommRing R]

/-- A map into a commutative ring `R` is continuous for the `I`-adic topology exactly when each of
its reductions modulo `I ^ (m + 1)` is locally constant. -/
theorem Ideal.continuous_adicTopology_iff_forall_isLocallyConstant (I : Ideal R) {f : X → R} :
    Continuous[_, I.adicTopology] f ↔
      ∀ m : ℕ, IsLocallyConstant fun x ↦ Ideal.Quotient.mk (I ^ (m + 1)) (f x) := by
  rw [Ideal.adicTopology_eq_iInf_induced, continuous_iInf_rng]
  refine forall_congr' fun m ↦ ?_
  let _ : TopologicalSpace (R ⧸ I ^ (m + 1)) := ⊥
  have : DiscreteTopology (R ⧸ I ^ (m + 1)) := discreteTopology_bot _
  rw [continuous_induced_rng, IsLocallyConstant.iff_continuous]
  exact Iff.rfl

/-- If the topology of `R` is `I`-adic, a map into `R` is continuous exactly when each of its
reductions modulo `I ^ (m + 1)` is locally constant. -/
theorem IsAdic.continuous_iff_forall_isLocallyConstant [TopologicalSpace R] {I : Ideal R}
    (hI : IsAdic I) {f : X → R} :
    Continuous f ↔ ∀ m : ℕ, IsLocallyConstant fun x ↦ Ideal.Quotient.mk (I ^ (m + 1)) (f x) := by
  rw [← Ideal.continuous_adicTopology_iff_forall_isLocallyConstant I]
  exact hI ▸ Iff.rfl

/-- The entries of a family of invertible matrices over `R` are all continuous for the `I`-adic
topology exactly when each reduction of the family to `GL n (R ⧸ I ^ (m + 1))` is locally
constant. -/
theorem Matrix.GeneralLinearGroup.forall_continuous_adicTopology_apply_iff {n : Type*} [Fintype n]
    [DecidableEq n] (I : Ideal R) {f : X → GL n R} :
    (∀ i j, Continuous[_, I.adicTopology] fun x ↦ f x i j) ↔
      ∀ m : ℕ, IsLocallyConstant fun x ↦
        GeneralLinearGroup.map (Ideal.Quotient.mk (I ^ (m + 1))) (f x) := by
  simp only [Ideal.continuous_adicTopology_iff_forall_isLocallyConstant I,
    IsLocallyConstant.iff_eventually_eq, GeneralLinearGroup.ext_iff, GeneralLinearGroup.map_apply,
    Filter.eventually_all]
  exact ⟨fun h m x i j ↦ h i j m x, fun h i j m x ↦ h m x i j⟩
