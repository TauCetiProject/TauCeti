/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# The maximal compact subgroup `K_ε` is `U(p) × U(q)`

Let `ε : ι → ℤˣ` be a sign vector, and let `p` and `q` be the numbers of indices of sign `1` and
`-1`. The block diagonal matrices for `ε` are the matrices `diag(a, b)`, with `a` on the indices of
sign `1` and `b` on those of sign `-1`, and `(u, v) ↦ diag(u, v)` is an isomorphism of topological
groups `U(p) × U(q) ≃ K_ε`. It carries the product of the normalized Haar measures to the
normalized Haar measure of `K_ε`, so integrals over `K_ε` are double integrals over the two unitary
groups. Either block may be empty; its unitary group is then trivial.

Numbering the indices of each sign `τ` by a bijection `e τ : Fin (N τ) ≃ {i // ε i = τ}` turns the
inverse isomorphism into a homomorphism `K_ε → ∀ τ, U(N τ)` indexed by the signs, which is the form
in which the irreducible representations of `K_ε` are pulled back from the unitary groups.

The blocks are indexed by `{i // ε i = 1}` and `{i // ¬ε i = 1}` and put together along
`Equiv.sumCompl (ε · = 1)`. These are not the index types of `TauCeti.Fock.posBlock` and
`TauCeti.Fock.negBlock`, which are `{i // ε i ≠ -1}` and `{i // ε i = -1}`.

## Main definitions and results

* `TauCeti.Fock.maxCompactBlocksEquiv`: the isomorphism `U(p) × U(q) ≃ₜ* K_ε`.
* `TauCeti.Fock.measurePreserving_maxCompactBlocksEquiv`: it preserves normalized Haar measure.
* `TauCeti.Fock.integral_haarProb_maxCompact`: an integral over `K_ε` is the double integral over
  `U(p)` and `U(q)`.
* `TauCeti.Fock.signBlocksHom`: the homomorphism from `K_ε` onto the product of the unitary groups
  of the sign blocks, in a given numbering of the blocks; it is bijective
  (`TauCeti.Fock.signBlocksHom_surjective`, `TauCeti.Fock.signBlocksHom_injective`) and sends the
  diagonal torus to the diagonal tori (`TauCeti.Fock.signBlocksHom_diagTorusK`).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean`: `New.signBlocksHom`,
`New.coe_signBlocksHom`, `New.continuous_signBlocksHom`, `New.signBlocksHom_surjective`,
`New.measurePreserving_signBlocksHom` and `New.integral_haarK_eq_integral_signBlocksHom`. Here the
homomorphism is an isomorphism of topological groups, and the integral formula holds for integrable
functions with values in a normed space. `TauCeti.Fock.signBlocksHom` corresponds to
`New.signBlocksHom`, with the blocks indexed by the signs and renumbered by `e τ`; its surjectivity
is deduced from `TauCeti.Fock.maxCompactBlocksEquiv`.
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

/-! ### The blocks of an element of `K_ε` in a numbering of the signs -/

section SignBlocks

variable {N : ℤˣ → ℕ} (e : ∀ τ, Fin (N τ) ≃ {i // ε i = τ})

/-- An element of `K_ε` vanishes off the diagonal blocks. -/
theorem maxCompact_apply_eq_zero_of_ne (k : maxCompact ε) {i j : ι} (hij : ε i ≠ ε j) :
    ((k : GL ι ℂ) : Matrix ι ι ℂ) i j = 0 :=
  mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1
    (mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.1 k.property).2 i j hij

private theorem toSquareBlock_mul_maxCompact (k k' : maxCompact ε) (τ : ℤˣ) :
    (((k * k' : maxCompact ε) : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε τ =
      ((k : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε τ *
        ((k' : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε τ := by
  rw [Subgroup.coe_mul, Units.val_mul]
  exact BlockTriangular.toSquareBlock_mul (A := ((k : GL ι ℂ) : Matrix ι ι ℂ))
    (fun i j hij ↦ maxCompact_apply_eq_zero_of_ne k hij.ne')
    (fun i j hij ↦ maxCompact_apply_eq_zero_of_ne k' hij.ne') τ

private theorem toSquareBlock_mem_unitaryGroup (k : maxCompact ε) (τ : ℤˣ) :
    ((k : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε τ ∈ Matrix.unitaryGroup {i // ε i = τ} ℂ := by
  have hstar : star (((k : GL ι ℂ) : Matrix ι ι ℂ)) = ((k⁻¹ : maxCompact ε) : GL ι ℂ) := by
    rw [Subgroup.coe_inv]
    exact (TauCeti.coe_inv_eq_star_of_mem_unitarySubgroup
      ((mem_maxCompact_iff ε).1 k.property).2).symm
  have hblock : star (((k : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε τ) =
      (star (((k : GL ι ℂ) : Matrix ι ι ℂ))).toSquareBlock ε τ := by
    rw [toSquareBlock_def, toSquareBlock_def, toBlock_def, toBlock_def, star_eq_conjTranspose,
      star_eq_conjTranspose, conjTranspose_submatrix]
  rw [Matrix.mem_unitaryGroup_iff', hblock, hstar, ← toSquareBlock_mul_maxCompact, inv_mul_cancel,
    Subgroup.coe_one, Units.val_one, toSquareBlock_one]

/-- The homomorphism from `K_ε` to the product over the signs `τ` of the unitary groups `U(N τ)`
that reads off the diagonal blocks of a matrix, for a numbering `e τ` of the indices of sign
`τ`. It is the inverse of `TauCeti.Fock.maxCompactBlocksEquiv` with the two blocks indexed by their
signs and renumbered. -/
noncomputable def signBlocksHom : maxCompact ε →* ∀ τ, Matrix.unitaryGroup (Fin (N τ)) ℂ where
  toFun k τ := ⟨(((k : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε τ).submatrix (e τ) (e τ),
    submatrix_equiv_mem_unitary.2 (toSquareBlock_mem_unitaryGroup k τ)⟩
  map_one' := funext fun τ ↦ Subtype.ext <| by simp
  map_mul' k k' := funext fun τ ↦ Subtype.ext <|
    (congrArg (·.submatrix (e τ) (e τ)) (toSquareBlock_mul_maxCompact k k' τ)).trans
      (submatrix_mul_equiv _ _ _ (e τ) _).symm

@[simp]
theorem coe_signBlocksHom (k : maxCompact ε) (τ : ℤˣ) :
    (signBlocksHom e k τ : Matrix (Fin (N τ)) (Fin (N τ)) ℂ) =
      (((k : GL ι ℂ) : Matrix ι ι ℂ).toSquareBlock ε τ).submatrix (e τ) (e τ) :=
  (rfl)

@[fun_prop]
theorem continuous_signBlocksHom : Continuous (signBlocksHom e) := by
  refine continuous_pi fun τ ↦ continuous_induced_rng.2 ?_
  refine continuous_matrix fun a b ↦ ?_
  exact (Units.continuous_val.comp continuous_subtypeVal).matrix_elem (e τ a).val (e τ b).val

/-- Every family of unitary matrices is the family of diagonal blocks of an element of `K_ε`. -/
theorem signBlocksHom_surjective : Function.Surjective (signBlocksHom e) := by
  intro u
  -- Transport the blocks along the numberings and put them together by `maxCompactBlocksEquiv`.
  let f : Fin (N (-1)) ≃ {i // ¬ε i = 1} :=
    (e (-1)).trans (Equiv.subtypeEquivRight fun _ ↦ Int.units_ne_iff_eq_neg.symm)
  let p : Matrix.unitaryGroup {i // ε i = 1} ℂ × Matrix.unitaryGroup {i // ¬ε i = 1} ℂ :=
    (⟨_, (submatrix_equiv_mem_unitary (e₁ := (e 1).symm) (e₂ := (e 1).symm)).2 (u 1).property⟩,
      ⟨_, (submatrix_equiv_mem_unitary (e₁ := f.symm) (e₂ := f.symm)).2 (u (-1)).property⟩)
  have h1 := coe_fst_maxCompactBlocksEquiv_symm_apply ε (maxCompactBlocksEquiv ε p)
  have h2 := coe_snd_maxCompactBlocksEquiv_symm_apply ε (maxCompactBlocksEquiv ε p)
  rw [ContinuousMulEquiv.symm_apply_apply] at h1 h2
  refine ⟨maxCompactBlocksEquiv ε p, funext fun τ ↦ Subtype.ext (Matrix.ext fun a b ↦ ?_)⟩
  rw [coe_signBlocksHom]
  rcases Int.units_eq_one_or τ with rfl | rfl
  · exact (congrFun₂ h1 (e 1 a) (e 1 b)).symm.trans (by simp [p])
  · exact (congrFun₂ h2 (f a) (f b)).symm.trans (by simp [p])

/-- An element of `K_ε` is determined by its diagonal blocks. -/
theorem signBlocksHom_injective : Function.Injective (signBlocksHom e) := by
  intro k k' h
  refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
  by_cases hij : ε i = ε j
  · have h' := congrFun (congrFun (congrArg Subtype.val (congrFun h (ε j)))
      ((e (ε j)).symm ⟨i, hij⟩)) ((e (ε j)).symm ⟨j, rfl⟩)
    simpa [toSquareBlock_def] using h'
  · rw [maxCompact_apply_eq_zero_of_ne k hij, maxCompact_apply_eq_zero_of_ne k' hij]

/-- The diagonal blocks of a diagonal matrix are the diagonal matrices of the parts of its
entries. -/
@[simp]
theorem signBlocksHom_diagTorusK (x : ι → Circle) (τ : ℤˣ) :
    signBlocksHom e (diagTorusK ε x) τ = unitaryTorusHom (Fin (N τ)) fun a ↦ x (e τ a) := by
  refine Subtype.ext ?_
  ext a b
  simp [toSquareBlock_def, diagonal_apply, Subtype.val_inj]

end SignBlocks

end TauCeti.Fock
