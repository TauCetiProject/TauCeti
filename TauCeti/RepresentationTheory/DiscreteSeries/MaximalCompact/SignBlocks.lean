/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.SignBlocks
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.Topology.Bases
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# `K_ε` is the product of the unitary groups of the two sign blocks

Let `ε : ι → ℤˣ` be a sign vector with `p` entries `1` and `q` entries `-1`. The maximal compact
subgroup `K_ε = U(ε) ∩ U(n)` (`TauCeti.Fock.maxCompact ε`) consists of the unitary matrices that
commute with `diag ε`, that is, the block diagonal matrices with unitary blocks. This file
identifies `K_ε` with `U(p) × U(q)`, as topological groups and as probability spaces:

* `TauCeti.Fock.signBlocksEquiv ε`: the isomorphism of topological groups
  `K_1 × K_1 ≃ₜ* K_ε`, `(u, v) ↦ blockDiagonalCompl (ε · = 1) u v`, where the two factors are the
  groups `TauCeti.Fock.maxCompact 1` of the index types `{i // ε i = 1}` and `{i // ¬ε i = 1}`,
  equal to their unitary groups (`TauCeti.Fock.maxCompact_one`).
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

/-- A block diagonal invertible matrix lies in `K_ε` exactly when both of its blocks are
unitary. -/
theorem blockDiagonalComplGL_mem_maxCompact_iff
    {g : GL {i // ε i = 1} ℂ × GL {i // ¬ε i = 1} ℂ} :
    blockDiagonalComplGL (ε · = 1) ℂ g ∈ maxCompact ε ↔
      g.1 ∈ maxCompact (1 : {i // ε i = 1} → ℤˣ) ∧ g.2 ∈ maxCompact (1 : {i // ¬ε i = 1} → ℤˣ) := by
  simp [maxCompact_one]

variable (ε) in
/-- The block diagonal homomorphism `K_1 × K_1 → K_ε` for the sign blocks of `ε`. -/
private def signBlocksHom :
    maxCompact (1 : {i // ε i = 1} → ℤˣ) × maxCompact (1 : {i // ¬ε i = 1} → ℤˣ) →*
      maxCompact ε :=
  ((blockDiagonalComplGL (ε · = 1) ℂ).comp
      ((maxCompact 1).subtype.prodMap (maxCompact 1).subtype)).codRestrict _
    fun g ↦ blockDiagonalComplGL_mem_maxCompact_iff.2 ⟨g.1.property, g.2.property⟩

@[simp]
private theorem coe_signBlocksHom
    (g : maxCompact (1 : {i // ε i = 1} → ℤˣ) × maxCompact (1 : {i // ¬ε i = 1} → ℤˣ)) :
    (signBlocksHom ε g : GL ι ℂ) =
      blockDiagonalComplGL (ε · = 1) ℂ ((g.1 : GL _ ℂ), (g.2 : GL _ ℂ)) :=
  (rfl)

private theorem signBlocksHom_bijective : Function.Bijective (signBlocksHom ε) := by
  refine ⟨(MonoidHom.injective_codRestrict _ _ _).2 ?_, fun k ↦ ?_⟩
  · exact blockDiagonalComplGL_injective.comp
      ((maxCompact 1).subtype_injective.prodMap (maxCompact 1).subtype_injective)
  · have hk := (mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε
      ((mem_maxCompact_iff ε).1 k.property).1).1 k.property
    obtain ⟨g, hg⟩ := exists_blockDiagonalComplGL_eq hk
    obtain ⟨h₁, h₂⟩ := blockDiagonalComplGL_mem_maxCompact_iff.1 (hg ▸ k.property)
    exact ⟨(⟨g.1, h₁⟩, ⟨g.2, h₂⟩), Subtype.ext hg⟩

private theorem continuous_signBlocksHom : Continuous (signBlocksHom ε) := by
  have hval : Continuous fun g ↦ ((signBlocksHom ε g : GL ι ℂ) : Matrix ι ι ℂ) := by
    simp only [coe_signBlocksHom, coe_blockDiagonalComplGL]
    fun_prop
  exact continuous_induced_rng.2
    (((maxCompact ε).subtype.comp (signBlocksHom ε)).continuous_iff_continuous_val.2 hval)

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

/-- The invertible matrix `signBlocksEquiv ε (u, v)` is `blockDiagonalComplGL (ε · = 1) ℂ (u, v)`;
its matrix is the block diagonal matrix with blocks `u` and `v`
(`TauCeti.coe_blockDiagonalComplGL`). -/
@[simp]
theorem coe_signBlocksEquiv
    (g : maxCompact (1 : {i // ε i = 1} → ℤˣ) × maxCompact (1 : {i // ¬ε i = 1} → ℤˣ)) :
    (signBlocksEquiv ε g : GL ι ℂ) =
      blockDiagonalComplGL (ε · = 1) ℂ ((g.1 : GL _ ℂ), (g.2 : GL _ ℂ)) :=
  coe_signBlocksHom g

/-- The blocks of `(signBlocksEquiv ε).symm k` are the diagonal blocks of `k`. -/
@[simp]
theorem coe_signBlocksEquiv_symm_fst (k : maxCompact ε) :
    ((((signBlocksEquiv ε).symm k).1 : GL {i // ε i = 1} ℂ) : Matrix _ _ ℂ) =
      ((k : GL ι ℂ) : Matrix ι ι ℂ).toBlock (ε · = 1) (ε · = 1) := by
  conv_rhs => rw [← (signBlocksEquiv ε).apply_symm_apply k, coe_signBlocksEquiv,
    coe_blockDiagonalComplGL]
  simp

/-- The blocks of `(signBlocksEquiv ε).symm k` are the diagonal blocks of `k`. -/
@[simp]
theorem coe_signBlocksEquiv_symm_snd (k : maxCompact ε) :
    ((((signBlocksEquiv ε).symm k).2 : GL {i // ¬ε i = 1} ℂ) : Matrix _ _ ℂ) =
      ((k : GL ι ℂ) : Matrix ι ι ℂ).toBlock (¬ε · = 1) (¬ε · = 1) := by
  conv_rhs => rw [← (signBlocksEquiv ε).apply_symm_apply k, coe_signBlocksEquiv,
    coe_blockDiagonalComplGL]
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
