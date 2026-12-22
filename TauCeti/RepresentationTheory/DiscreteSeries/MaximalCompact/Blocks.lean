/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# The maximal compact subgroup `K_ε` is `U(p) × U(q)`

Let `ε : ι → ℤˣ` be a sign vector, and let `p` and `q` be the numbers of indices of sign `1` and
`-1`. The block diagonal matrices for `ε` are the matrices `diag(a, b)`, with `a` on the indices of
sign `1` and `b` on those of sign `-1`, and `(u, v) ↦ diag(u, v)` is an isomorphism of topological
groups `U(p) × U(q) ≃ K_ε`. It carries the product of the normalized Haar measures to the
normalized Haar measure of `K_ε`, so integrals over `K_ε` are double integrals over the two unitary
groups. Either block may be empty; its unitary group is then trivial.

The blocks are indexed by `{i // ε i = 1}` and `{i // ¬ε i = 1}` and put together along
`Equiv.sumCompl (ε · = 1)`. These are not the index types of `TauCeti.Fock.posBlock` and
`TauCeti.Fock.negBlock`, which are `{i // ε i ≠ -1}` and `{i // ε i = -1}`.

## Main definitions and results

* `TauCeti.Fock.maxCompactBlocksEquiv`: the isomorphism `U(p) × U(q) ≃ₜ* K_ε`.
* `TauCeti.Fock.measurePreserving_maxCompactBlocksEquiv`: it preserves normalized Haar measure.
* `TauCeti.Fock.integral_haarProb_maxCompact`: an integral over `K_ε` is the double integral over
  `U(p)` and `U(q)`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean`: `New.signBlocksHom`,
`New.coe_signBlocksHom`, `New.continuous_signBlocksHom`, `New.signBlocksHom_surjective`,
`New.measurePreserving_signBlocksHom` and `New.integral_haarK_eq_integral_signBlocksHom`. Here the
homomorphism is an isomorphism of topological groups, and the integral formula holds for integrable
functions with values in a normed space.
-/

public section

open MeasureTheory Matrix

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ)

/-- The homomorphism `(u, v) ↦ diag(u, v)` underlying `TauCeti.Fock.maxCompactBlocksEquiv`. -/
private noncomputable def maxCompactBlocksHom :
    Matrix.unitaryGroup {i // ε i = 1} ℂ × Matrix.unitaryGroup {i // ¬ε i = 1} ℂ →*
      maxCompact ε :=
  (Unitary.toUnits.comp ((unitaryReindexContinuousMulEquiv ℂ
    (Equiv.sumCompl (ε · = 1))).toMulEquiv.toMonoidHom.comp UnitaryGroup.sum)).codRestrict _
    fun p ↦ mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.2
      ⟨Subtype.property _, mem_blockDiagonalSubalgebra_iff_exists_fromBlocks.2 ⟨p.1, p.2, by simp⟩⟩

private theorem coe_maxCompactBlocksHom
    (p : Matrix.unitaryGroup {i // ε i = 1} ℂ × Matrix.unitaryGroup {i // ¬ε i = 1} ℂ) :
    ((maxCompactBlocksHom ε p : GL ι ℂ) : Matrix ι ι ℂ) =
      reindex (Equiv.sumCompl (ε · = 1)) (Equiv.sumCompl (ε · = 1))
        (fromBlocks (p.1 : Matrix _ _ ℂ) 0 0 p.2) := by
  simp [maxCompactBlocksHom]

private theorem continuous_maxCompactBlocksHom : Continuous (maxCompactBlocksHom ε) :=
  continuous_induced_rng.2 <| Unitary.continuous_toUnits.comp <|
    (unitaryReindexContinuousMulEquiv ℂ (Equiv.sumCompl (ε · = 1))).continuous.comp
      UnitaryGroup.continuous_sum

private theorem maxCompactBlocksHom_bijective : Function.Bijective (maxCompactBlocksHom ε) := by
  refine ⟨fun p p' h ↦ ?_, fun k ↦ ?_⟩
  · have h' := congrArg (fun k : maxCompact ε ↦ ((k : GL ι ℂ) : Matrix ι ι ℂ)) h
    simp only [coe_maxCompactBlocksHom, EmbeddingLike.apply_eq_iff_eq, fromBlocks_inj] at h'
    exact Prod.ext (Subtype.ext h'.1) (Subtype.ext h'.2.2.2)
  · obtain ⟨hu, hb⟩ :=
      mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property
    obtain ⟨a, b, hab⟩ := mem_blockDiagonalSubalgebra_iff_exists_fromBlocks.1 hb
    obtain ⟨ha, hb⟩ := (reindex_fromBlocks_zero_zero_mem_unitary_iff _).1 (hab ▸ hu)
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext (Units.ext ((coe_maxCompactBlocksHom ε _).trans hab))⟩

/-- **`K_ε` is `U(p) × U(q)`.** The isomorphism of topological groups `(u, v) ↦ diag(u, v)` from
the product of the unitary groups on the indices of sign `1` and on the other indices, those of
sign `-1`, onto the maximal compact subgroup `K_ε` of `U(ε)`. -/
noncomputable def maxCompactBlocksEquiv :
    Matrix.unitaryGroup {i // ε i = 1} ℂ × Matrix.unitaryGroup {i // ¬ε i = 1} ℂ ≃ₜ*
      maxCompact ε :=
  ContinuousMulEquiv.ofBijectiveOfCompact (maxCompactBlocksHom ε)
    (continuous_maxCompactBlocksHom ε) (maxCompactBlocksHom_bijective ε)

/-- The matrix underlying `TauCeti.Fock.maxCompactBlocksEquiv ε (u, v)` is `diag(u, v)`. -/
@[simp]
theorem coe_maxCompactBlocksEquiv
    (p : Matrix.unitaryGroup {i // ε i = 1} ℂ × Matrix.unitaryGroup {i // ¬ε i = 1} ℂ) :
    ((maxCompactBlocksEquiv ε p : GL ι ℂ) : Matrix ι ι ℂ) =
      reindex (Equiv.sumCompl (ε · = 1)) (Equiv.sumCompl (ε · = 1))
        (fromBlocks (p.1 : Matrix _ _ ℂ) 0 0 p.2) := by
  rw [maxCompactBlocksEquiv, ContinuousMulEquiv.coe_ofBijectiveOfCompact, coe_maxCompactBlocksHom]

/-- The first component of `(TauCeti.Fock.maxCompactBlocksEquiv ε).symm k` is the block of `k` on
the indices of sign `1`. -/
@[simp]
theorem coe_fst_maxCompactBlocksEquiv_symm_apply (k : maxCompact ε) :
    (((maxCompactBlocksEquiv ε).symm k).1 : Matrix {i // ε i = 1} {i // ε i = 1} ℂ) =
      ((k : GL ι ℂ) : Matrix ι ι ℂ).submatrix (↑) (↑) := by
  obtain ⟨p, rfl⟩ := (maxCompactBlocksEquiv ε).surjective k
  ext i j
  simp

/-- The second component of `(TauCeti.Fock.maxCompactBlocksEquiv ε).symm k` is the block of `k` on
the indices of sign `-1`. -/
@[simp]
theorem coe_snd_maxCompactBlocksEquiv_symm_apply (k : maxCompact ε) :
    (((maxCompactBlocksEquiv ε).symm k).2 : Matrix {i // ¬ε i = 1} {i // ¬ε i = 1} ℂ) =
      ((k : GL ι ℂ) : Matrix ι ι ℂ).submatrix (↑) (↑) := by
  obtain ⟨p, rfl⟩ := (maxCompactBlocksEquiv ε).surjective k
  ext i j
  simp

/-- The isomorphism `U(p) × U(q) ≃ₜ* K_ε` carries the product of the normalized Haar measures to
the normalized Haar measure of `K_ε`. -/
theorem measurePreserving_maxCompactBlocksEquiv :
    MeasurePreserving (maxCompactBlocksEquiv ε)
      ((haarProb (Matrix.unitaryGroup {i // ε i = 1} ℂ)).prod
        (haarProb (Matrix.unitaryGroup {i // ¬ε i = 1} ℂ)))
      (haarProb (maxCompact ε)) :=
  MonoidHom.measurePreserving (f := (maxCompactBlocksEquiv ε).toMulEquiv.toMonoidHom)
    (maxCompactBlocksEquiv ε).continuous (maxCompactBlocksEquiv ε).surjective (by simp)

variable {ε}

/-- **Fubini's theorem on `K_ε ≃ U(p) × U(q)`.** The integral over `K_ε` of an integrable function,
in particular of a continuous one, is the double integral over the two unitary blocks, all for
normalized Haar measure. -/
theorem integral_haarProb_maxCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : maxCompact ε → E} (hφ : Integrable φ (haarProb (maxCompact ε))) :
    ∫ k, φ k ∂haarProb (maxCompact ε) =
      ∫ u, ∫ v, φ (maxCompactBlocksEquiv ε (u, v))
        ∂haarProb (Matrix.unitaryGroup {i // ¬ε i = 1} ℂ)
        ∂haarProb (Matrix.unitaryGroup {i // ε i = 1} ℂ) := by
  have h_emb := (maxCompactBlocksEquiv ε).toHomeomorph.measurableEmbedding
  have h_mp := measurePreserving_maxCompactBlocksEquiv ε
  rw [← h_mp.integral_comp h_emb]
  exact integral_prod _ ((h_mp.integrable_comp_emb h_emb).2 hφ)

end TauCeti.Fock
