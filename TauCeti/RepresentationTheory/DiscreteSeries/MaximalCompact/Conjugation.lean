/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.FiberSubgroup
public import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact
import TauCeti.Data.Fintype.Fiber.Numbering
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.PermutationGL
import TauCeti.RepresentationTheory.DiscreteSeries.MaximalCompact.Blocks

/-!
# Conjugacy classes of the maximal compact subgroup of `U(p, q)`

Let `ε : ι → ℤˣ` be signs and `K = K_ε ≅ U(p) × U(q)` the maximal compact subgroup of `U(ε)`. Every
element of `K` is conjugate in `K` to a diagonal matrix, and the diagonal matrices with entries
`x ∘ w` and `x` are conjugate for every permutation `w` of the indices that preserves `ε`. So a
class function on `K`, such as the character `χ_ν = TauCeti.Fock.kTypeChar ε ν`, is determined by
its values on the diagonal torus, where it is invariant under these permutations.

## Main results

* `TauCeti.Fock.exists_isConj_diagTorusK`: every element of `K_ε` is conjugate to a diagonal matrix.
* `TauCeti.Fock.isConj_diagTorusK_comp_perm`: a permutation of the coordinates that preserves `ε`
  is a conjugation in `K_ε`.
* `TauCeti.Fock.kTypeChar_eq_of_isConj`, `TauCeti.Fock.kTypeChar_diagTorusK_comp_perm`: the
  character `χ_ν` is a class function, invariant on the torus under these permutations.

## Provenance

Adapted from `New.Orbital.exists_conj_diagTorusK` and
`New.Orbital.apply_comp_perm_of_conj_invariant` in
`src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-- **Every element of `K_ε` is conjugate in `K_ε` to a diagonal matrix.** -/
theorem exists_isConj_diagTorusK (k : maxCompact ε) :
    ∃ x : ι → Circle, IsConj k (diagTorusK ε x) := by
  let e (τ : ℤˣ) := (Fintype.equivFin {i // ε i = τ}).symm
  -- Diagonalize each block, and put the unitary matrices and the eigenvalues together.
  choose z hz using fun τ ↦ exists_isConj_unitaryTorusHom (signBlocksHom e k τ)
  choose u hu using fun τ ↦ isConj_iff.1 (hz τ)
  obtain ⟨y, hy⟩ := signBlocksHom_surjective e u
  refine ⟨(Equiv.piFiberNumbering e Circle).symm z,
    isConj_iff.2 ⟨y, signBlocksHom_injective e (funext fun τ ↦ ?_)⟩⟩
  rw [map_mul, map_mul, map_inv, hy, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, hu,
    signBlocksHom_diagTorusK]
  simp only [Equiv.piFiberNumbering_symm_apply_apply]

/-- **The Weyl group of `K_ε`.** If the permutation `w` of the indices preserves the signs `ε`, then
the diagonal matrices with entries `x ∘ w` and `x` are conjugate in `K_ε`, by a permutation
matrix. -/
theorem isConj_diagTorusK_comp_perm {w : Equiv.Perm ι} (hw : w ∈ fiberSubgroup ε)
    (x : ι → Circle) : IsConj (diagTorusK ε (x ∘ w)) (diagTorusK ε x) := by
  have hmem : permutationGL (k := ℂ) w ∈ maxCompact ε := by
    refine mem_maxCompact_iff_mem_unitaryGroup_and_mem_blockDiagonalSubalgebra.2
      ⟨mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 (permutationGL_mem_unitarySubgroup w),
        mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 fun i j hij ↦ ?_⟩
    rw [permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, ite_eq_right]
    rintro h
    refine hij ?_
    have : w⁻¹ i = j := by simpa [eq_comm] using h
    rw [← this]
    exact (mem_fiberSubgroup.1 (inv_mem hw) i).symm
  refine isConj_iff.2 ⟨⟨permutationGL w, hmem⟩, Subtype.ext ?_⟩
  refine (permutationGL_mul_mul_inv w _).trans (Units.ext ?_)
  ext i j
  simp [Matrix.diagonal_apply]

/-- The character `χ_ν` takes the same value at conjugate elements of `K_ε`. -/
theorem kTypeChar_eq_of_isConj (ν : ι → ℤ) {k k' : maxCompact ε} (h : IsConj k k') :
    kTypeChar ε ν k = kTypeChar ε ν k' := by
  obtain ⟨y, rfl⟩ := isConj_iff.1 h
  simpa using (kTypeChar_conj ε ν k y⁻¹).symm

/-- On the torus, `χ_ν` is invariant under the permutations that preserve the signs `ε`. -/
theorem kTypeChar_diagTorusK_comp_perm (ν : ι → ℤ) {w : Equiv.Perm ι} (hw : w ∈ fiberSubgroup ε)
    (x : ι → Circle) :
    kTypeChar ε ν (diagTorusK ε (x ∘ w)) = kTypeChar ε ν (diagTorusK ε x) :=
  kTypeChar_eq_of_isConj ν (isConj_diagTorusK_comp_perm hw x)

end TauCeti.Fock
