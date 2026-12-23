/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Reindex
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Reindex

/-!
# Renumbering the maximal compact subgroup of `U(ε)`

Let `ε : ι → ℤˣ` be signs, `K_ε = TauCeti.Fock.maxCompact ε` the maximal compact subgroup of the
unitary group `U(ε)`, and `e : m ≃ ι` a bijection of index types. Then `k ↦ (k_{e i, e j})` is an
isomorphism of topological groups from `K_ε` to `K_{ε ∘ e}`, and it preserves the Haar probability
measures. So integrals over the maximal compact subgroup do not depend on the numbering of the
indices.

## Main definitions and results

* `TauCeti.Fock.reindexMaxCompact`: the isomorphism `K_ε ≃ K_{ε ∘ e}`.
* `TauCeti.Fock.measurePreserving_reindexMaxCompact`: it preserves the Haar probability measures.
* `TauCeti.Fock.integral_reindexMaxCompact`: the resulting formula for integrals.
-/

public section

open MeasureTheory Matrix

namespace TauCeti.Fock

variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]

/-- **Renumbering the maximal compact subgroup** along `e : m ≃ ι`: the isomorphism of topological
groups `k ↦ (k_{e i, e j})` from `K_ε` to the maximal compact subgroup of `U(ε ∘ e)`. -/
noncomputable def reindexMaxCompact (ε : ι → ℤˣ) (e : m ≃ ι) :
    maxCompact ε ≃ₜ* maxCompact (ε ∘ e) :=
  (GeneralLinearGroup.reindexContinuousMulEquiv ℂ e.symm).ofSubgroups _ _ <| by
    trans (maxCompact ε).map (e.symm.reindexGL ℂ : GL ι ℂ →* GL m ℂ)
    · refine congrArg (fun f ↦ Subgroup.map f _) (MonoidHom.ext fun g ↦ ?_)
      exact congrFun (GeneralLinearGroup.coe_reindexContinuousMulEquiv _) g
    · ext g
      rw [Equiv.mem_map_reindexGL_iff, mem_maxCompact_iff, mem_maxCompact_iff,
        ← Equiv.mem_map_reindexGL_iff, ← Equiv.mem_map_reindexGL_iff,
        Equiv.map_reindexGL_unitaryGroupOf, Equiv.map_reindexGL_unitarySubgroup, reindex_apply,
        Equiv.symm_symm, ← signMatrix_comp_equiv]

/-- The matrix of the renumbered element of `K_ε`. -/
@[simp]
theorem coe_reindexMaxCompact_apply (ε : ι → ℤˣ) (e : m ≃ ι) (k : maxCompact ε) :
    ((reindexMaxCompact ε e k : GL m ℂ) : Matrix m m ℂ) =
      ((k : GL ι ℂ) : Matrix ι ι ℂ).submatrix e e := by
  simp [reindexMaxCompact]

/-- The inverse of `TauCeti.Fock.reindexMaxCompact ε e` renumbers along `e.symm`. -/
@[simp]
theorem coe_symm_reindexMaxCompact_apply (ε : ι → ℤˣ) (e : m ≃ ι) (k : maxCompact (ε ∘ e)) :
    (((reindexMaxCompact ε e).symm k : GL ι ℂ) : Matrix ι ι ℂ) =
      ((k : GL m ℂ) : Matrix m m ℂ).submatrix e.symm e.symm := by
  simp [reindexMaxCompact]

/-- Renumbering `K_ε` preserves the Haar probability measures. -/
theorem measurePreserving_reindexMaxCompact (ε : ι → ℤˣ) (e : m ≃ ι) :
    MeasurePreserving (reindexMaxCompact ε e) (haarProb (maxCompact ε))
      (haarProb (maxCompact (ε ∘ e))) := by
  have h_meas : Measurable (reindexMaxCompact ε e) := (reindexMaxCompact ε e).continuous.measurable
  have h_prob : IsProbabilityMeasure ((haarProb (maxCompact ε)).map (reindexMaxCompact ε e)) :=
    (Measure.isProbabilityMeasure_map_iff h_meas.aemeasurable).2 inferInstance
  have h_haar := (reindexMaxCompact ε e).isHaarMeasure_map (haarProb (maxCompact ε))
  exact ⟨h_meas, Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

/-- Integrals over `K_{ε ∘ e}` are integrals over `K_ε` of the renumbered function. -/
theorem integral_reindexMaxCompact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ε : ι → ℤˣ) (e : m ≃ ι) (f : maxCompact (ε ∘ e) → F) :
    ∫ k, f (reindexMaxCompact ε e k) ∂haarProb (maxCompact ε) =
      ∫ k, f k ∂haarProb (maxCompact (ε ∘ e)) :=
  (measurePreserving_reindexMaxCompact ε e).integral_comp
    (reindexMaxCompact ε e).toHomeomorph.measurableEmbedding f

end TauCeti.Fock
