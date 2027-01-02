/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.StronglyCuspidal.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical

/-!
# Strongly cuspidal functions on `GL_m` of a local field

Let `F` be a nonarchimedean local field with ring of integers `𝒪`. Let `b` rank the indices in `m`
into blocks, and let `N` be the group of block unitriangular matrices for `b`, the unipotent radical
of a standard parabolic subgroup `P` of `GL_m(F)`.

Let `H` be a subgroup of `GL_m(F)` that contains `GL_m(𝒪)` and is compact modulo the centre, for
instance `Z GL_m(𝒪)`, and let `σ` be a smooth representation of `H` without coinvariants under
`H ∩ N`. The matrix coefficients of `σ`, extended by zero to `GL_m(F)`, are strongly cuspidal along
`N`, because `P` normalizes `N` and the Iwasawa decomposition `GL_m(F) = GL_m(𝒪) P` reduces all
conjugates of `N` to `N` itself.

An example is `H = Z GL_m(𝒪)`, with `Z` acting on `σ` by a character, if the restriction of `σ` to
`GL_m(𝒪)` is inflated from an irreducible cuspidal representation of `GL_m` of the residue field.
Then `σ` has no coinvariants under `H ∩ N` for any proper standard parabolic subgroup, and the
functions are matrix coefficients of the compact induction of `σ`, which is a depth-zero
supercuspidal representation. These facts about `σ` and its compact induction are not proved here.

For a representation of `GL_m(F)` that is compact modulo the centre, strong cuspidality along `N`
is `Representation.HasCompactMatrixCoefficientsModCenter.isStronglyCuspidal_matrixCoefficient`, with
the closed embedding `TauCeti.isClosedEmbedding_mk_unitriangularSubgroup`.

## Main results

* `Representation.isStronglyCuspidal_extend_matrixCoefficient_of_integralGL_le`: the matrix
  coefficients of `σ`, extended by zero, are strongly cuspidal along `N`.
-/

public section

open Function Matrix MeasureTheory Measure Module TauCeti ValuativeRel

namespace Representation

/-- **Strongly cuspidal functions on `GL_m(F)` from a subgroup containing `GL_m(𝒪)`.** Let `H`
contain `GL_m(𝒪)` and be compact modulo the centre, and let `σ` be a smooth representation of `H`.
If `σ` has no coinvariants under the block unitriangular matrices in `H`, then its matrix
coefficients, extended by zero to `GL_m(F)`, are strongly cuspidal along the block unitriangular
matrices over `F`. -/
theorem isStronglyCuspidal_extend_matrixCoefficient_of_integralGL_le {𝕜 F V m α : Type*} [RCLike 𝕜]
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Fintype m]
    [DecidableEq m] [LinearOrder α] [MeasurableSpace (GL m F)] [BorelSpace (GL m F)]
    [AddCommGroup V] [Module 𝕜 V] {b : m → α} {lam : Measure (unitriangularSubgroup b F)}
    [lam.IsMulRightInvariant] [IsFiniteMeasureOnCompacts lam] {H : Subgroup (GL m F)}
    [CompactSpace (H ⧸ (Subgroup.center (GL m F)).subgroupOf H)]
    {σ : Representation 𝕜 H V} [IsSmooth σ] (hH : HeckeRing.GLn.integralGL 𝒪[F] F m ≤ H)
    (hσ : Coinvariants.ker (σ.comp ((unitriangularSubgroup b F).subgroupOf H).subtype) = ⊤)
    (l : Dual 𝕜 V) (v : V) :
    lam.IsStronglyCuspidal (extend ((↑) : H → GL m F) (σ.matrixCoefficient l v) 0) := by
  refine isStronglyCuspidal_extend_matrixCoefficient_of_forall_exists_mul
    (Subgroup.isOpen_mono hH (HeckeRing.GLn.isOpen_integralGL_integer F m))
    (isClosedEmbedding_mk_unitriangularSubgroup b).isProperMap (fun g ↦ ?_) hσ l v
  obtain ⟨k, hk, p, hp, rfl⟩ := exists_mem_integralGL_mul_mem_blockTriangularGroup 𝒪[F] b g
  exact ⟨k, hH hk, p, blockTriangularGroup_le_normalizer_unitriangularSubgroup F b hp, rfl⟩

end Representation
