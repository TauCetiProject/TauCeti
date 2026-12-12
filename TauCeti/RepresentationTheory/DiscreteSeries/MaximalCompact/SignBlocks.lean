/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.SignBlocks
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# `K_ε` is the product of the unitary groups of the two sign blocks

Let `ε : ι → ℤˣ` be a sign vector with `p` entries `1` and `q` entries `-1`. The maximal compact
subgroup `K_ε = U(ε) ∩ U(n)` (`TauCeti.Fock.maxCompact ε`) consists of the unitary matrices that
commute with `diag ε`, that is, the block diagonal matrices with unitary blocks. This file
identifies `K_ε` with `U(p) × U(q)`, as topological groups and as probability spaces:

* `TauCeti.Fock.signBlocksEquiv ε`: the isomorphism of topological groups
  `K_1 × K_1 ≃ₜ* K_ε`, `(u, v) ↦ signBlocks ε u v`, where the two factors are the groups
  `TauCeti.Fock.maxCompact 1` of the index types `{i // ε i = 1}` and `{i // ¬ε i = 1}`, equal to
  their unitary groups (`TauCeti.Fock.maxCompact_one`).
* `TauCeti.Fock.measurePreserving_signBlocksEquiv`: it carries the product of the Haar probability
  measures to the Haar probability measure of `K_ε`.
* `TauCeti.Fock.integral_maxCompact_eq_integral_integral`: Fubini's theorem on `K_ε`, the
  integral of an integrable function over `K_ε` as an iterated integral over `U(p)` and `U(q)`.

This reduces integrals over `K_ε` to integrals over unitary groups `U(m)`, one block at a time.
For instance, invariance of an integral over `K_ε` under left translation by an invertible block
diagonal matrix follows from the corresponding invariance over each `U(m)`.

## Provenance

Adapted from `New.signBlocksHom`, `New.signBlocksHom_surjective`,
`New.measurePreserving_signBlocksHom` and `New.integral_haarK_eq_integral_signBlocksHom` in
`src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean` of [lsernau/grh-lean][grh] at
`72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). There the factors are the unitary groups
`U(1)` of the blocks, the map is a surjective homomorphism, and Fubini's theorem is stated for
continuous functions; here the map is an isomorphism of topological groups onto `K_ε` and Fubini's
theorem holds for integrable functions.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean
-/

public section

open MeasureTheory Matrix

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- For the constant sign vector `1`, the maximal compact subgroup `K_1` is the unitary group: the
form `diag 1` is the standard hermitian form. -/
theorem maxCompact_one : maxCompact (1 : ι → ℤˣ) = unitarySubgroup (GL ι ℂ) := by
  ext g
  rw [mem_maxCompact_iff, and_iff_right_iff_imp, mem_unitarySubgroup_GL_iff_mem_unitaryGroup,
    mem_unitaryGroup_iff']
  intro hg
  rw [mem_unitaryGroupOf_iff, signMatrix_one, Matrix.mul_one, hg]

/-- An invertible matrix lies in `K_1` exactly when it is unitary. -/
theorem mem_maxCompact_one_iff {g : GL ι ℂ} :
    g ∈ maxCompact (1 : ι → ℤˣ) ↔ (g : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [maxCompact_one, mem_unitarySubgroup_GL_iff_mem_unitaryGroup]

/-- A block diagonal invertible matrix lies in `K_ε` exactly when both of its blocks are
unitary. -/
theorem signBlocksGL_mem_maxCompact_iff {g : GL {i // ε i = 1} ℂ × GL {i // ¬ε i = 1} ℂ} :
    signBlocksGL ε ℂ g ∈ maxCompact ε ↔
      g.1 ∈ maxCompact (1 : {i // ε i = 1} → ℤˣ) ∧ g.2 ∈ maxCompact (1 : {i // ¬ε i = 1} → ℤˣ) := by
  rw [mem_maxCompact_one_iff, mem_maxCompact_one_iff, ← signBlocks_mem_unitaryGroup_iff,
    ← coe_signBlocksGL, ← mem_unitarySubgroup_GL_iff_mem_unitaryGroup, mem_maxCompact_iff,
    and_iff_right_iff_imp]
  -- A unitary matrix commuting with `diag ε` preserves the form `diag ε`.
  intro hg
  have hcomm : Commute (signBlocks ε (g.1 : Matrix _ _ ℂ) g.2) (signMatrix ε) :=
    mem_blockDiagonalSubalgebra.1 (signBlocks_mem_blockDiagonalSubalgebra _ _)
  rw [mem_unitarySubgroup_GL_iff_mem_unitaryGroup, mem_unitaryGroup_iff', coe_signBlocksGL] at hg
  rw [mem_unitaryGroupOf_iff, coe_signBlocksGL, Matrix.mul_assoc, ← hcomm.eq, ← Matrix.mul_assoc,
    hg, Matrix.one_mul]

variable (ε) in
/-- The block diagonal homomorphism `K_1 × K_1 → K_ε` for the sign blocks of `ε`. -/
private def signBlocksHom :
    maxCompact (1 : {i // ε i = 1} → ℤˣ) × maxCompact (1 : {i // ¬ε i = 1} → ℤˣ) →*
      maxCompact ε :=
  ((signBlocksGL ε ℂ).comp ((maxCompact 1).subtype.prodMap (maxCompact 1).subtype)).codRestrict _
    fun g ↦ signBlocksGL_mem_maxCompact_iff.2 ⟨g.1.property, g.2.property⟩

private theorem coe_signBlocksHom
    (g : maxCompact (1 : {i // ε i = 1} → ℤˣ) × maxCompact (1 : {i // ¬ε i = 1} → ℤˣ)) :
    ((signBlocksHom ε g : GL ι ℂ) : Matrix ι ι ℂ) =
      signBlocks ε ((g.1 : GL {i // ε i = 1} ℂ) : Matrix _ _ ℂ)
        ((g.2 : GL {i // ¬ε i = 1} ℂ) : Matrix _ _ ℂ) := by
  simp [signBlocksHom]

private theorem signBlocksHom_bijective : Function.Bijective (signBlocksHom ε) := by
  refine ⟨fun g h hgh ↦ ?_, fun k ↦ ?_⟩
  · have := signBlocksGL_injective (congrArg (fun k : maxCompact ε ↦ (k : GL ι ℂ)) hgh)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (Subtype.ext (congrArg Prod.snd this))
  · have hk := (mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε
      ((mem_maxCompact_iff ε).1 k.property).1).1 k.property
    obtain ⟨g, hg⟩ := exists_signBlocksGL_eq hk
    obtain ⟨h₁, h₂⟩ := signBlocksGL_mem_maxCompact_iff.1 (hg ▸ k.property)
    exact ⟨(⟨g.1, h₁⟩, ⟨g.2, h₂⟩), Subtype.ext hg⟩

private theorem continuous_signBlocksHom : Continuous (signBlocksHom ε) := by
  have hval : Continuous fun g ↦ ((signBlocksHom ε g : GL ι ℂ) : Matrix ι ι ℂ) := by
    simp_rw [coe_signBlocksHom]
    fun_prop
  -- The topology of `GL ι ℂ` is induced by the pair `(g, g⁻¹)` of matrices, and the inverse of
  -- `signBlocksHom ε g` is `signBlocksHom ε g⁻¹`.
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨hval, ?_⟩)
  simpa [Function.comp_def] using hval.comp continuous_inv

variable (ε) in
/-- **`K_ε = U(p) × U(q)`.** The isomorphism of topological groups `K_1 × K_1 ≃ₜ* K_ε` that puts
two unitary matrices on the diagonal blocks of the sign blocks of `ε`; the first factor is the
unitary group of the `p` indices of sign `1`, the second that of the `q` indices of sign `-1`
(`TauCeti.Fock.maxCompact_one`). -/
noncomputable def signBlocksEquiv :
    maxCompact (1 : {i // ε i = 1} → ℤˣ) × maxCompact (1 : {i // ¬ε i = 1} → ℤˣ) ≃ₜ*
      maxCompact ε where
  toMulEquiv := MulEquiv.ofBijective (signBlocksHom ε) signBlocksHom_bijective
  continuous_toFun := continuous_signBlocksHom
  continuous_invFun :=
    (continuous_signBlocksHom.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ signBlocksHom_bijective)).symm.continuous

/-- The matrix of `signBlocksEquiv ε (u, v)` is the block diagonal matrix with blocks `u` and
`v`. -/
@[simp]
theorem coe_signBlocksEquiv
    (g : maxCompact (1 : {i // ε i = 1} → ℤˣ) × maxCompact (1 : {i // ¬ε i = 1} → ℤˣ)) :
    ((signBlocksEquiv ε g : GL ι ℂ) : Matrix ι ι ℂ) =
      signBlocks ε ((g.1 : GL {i // ε i = 1} ℂ) : Matrix _ _ ℂ)
        ((g.2 : GL {i // ¬ε i = 1} ℂ) : Matrix _ _ ℂ) :=
  coe_signBlocksHom g

/-- The blocks of `(signBlocksEquiv ε).symm k` are the diagonal blocks of `k`. -/
@[simp]
theorem coe_signBlocksEquiv_symm_fst (k : maxCompact ε) :
    ((((signBlocksEquiv ε).symm k).1 : GL {i // ε i = 1} ℂ) : Matrix _ _ ℂ) =
      ((k : GL ι ℂ) : Matrix ι ι ℂ).toBlock (ε · = 1) (ε · = 1) := by
  conv_rhs => rw [← (signBlocksEquiv ε).apply_symm_apply k, coe_signBlocksEquiv]
  simp

/-- The blocks of `(signBlocksEquiv ε).symm k` are the diagonal blocks of `k`. -/
@[simp]
theorem coe_signBlocksEquiv_symm_snd (k : maxCompact ε) :
    ((((signBlocksEquiv ε).symm k).2 : GL {i // ¬ε i = 1} ℂ) : Matrix _ _ ℂ) =
      ((k : GL ι ℂ) : Matrix ι ι ℂ).toBlock (¬ε · = 1) (¬ε · = 1) := by
  conv_rhs => rw [← (signBlocksEquiv ε).apply_symm_apply k, coe_signBlocksEquiv]
  simp

/-- The isomorphism `K_1 × K_1 ≃ₜ* K_ε` carries the product of the Haar probability measures of
the two unitary groups to the Haar probability measure of `K_ε`. -/
theorem measurePreserving_signBlocksEquiv :
    MeasurePreserving (signBlocksEquiv ε)
      ((haarProb (maxCompact (1 : {i // ε i = 1} → ℤˣ))).prod
        (haarProb (maxCompact (1 : {i // ¬ε i = 1} → ℤˣ))))
      (haarProb (maxCompact ε)) := by
  -- A surjective continuous homomorphism onto a compact group preserves Haar probability measures.
  exact MonoidHom.measurePreserving (f := (signBlocksEquiv ε).toMulEquiv.toMonoidHom)
    (signBlocksEquiv ε).continuous (signBlocksEquiv ε).surjective
    (by rw [measure_univ, measure_univ])

/-- **Fubini's theorem on `K_ε = U(p) × U(q)`.** The integral of an integrable function over `K_ε`,
for its Haar probability measure, is the iterated integral over the unitary groups of the two sign
blocks. -/
theorem integral_maxCompact_eq_integral_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : maxCompact ε → E} (hφ : Integrable φ (haarProb (maxCompact ε))) :
    ∫ k, φ k ∂haarProb (maxCompact ε) =
      ∫ u, ∫ v, φ (signBlocksEquiv ε (u, v)) ∂haarProb (maxCompact (1 : {i // ¬ε i = 1} → ℤˣ))
        ∂haarProb (maxCompact (1 : {i // ε i = 1} → ℤˣ)) := by
  let e := (signBlocksEquiv ε).toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e _ _ := measurePreserving_signBlocksEquiv
  rw [← he.integral_comp' φ]
  exact integral_prod (fun x ↦ φ (e x)) (he.integrable_comp_of_integrable hφ)

end TauCeti.Fock
