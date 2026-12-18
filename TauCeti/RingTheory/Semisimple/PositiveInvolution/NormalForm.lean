/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RingTheory.Semisimple.PositiveInvolution.Blocks
public import TauCeti.RingTheory.Semisimple.PositiveInvolution.StandardAdjoint
import TauCeti.Algebra.Quaternion.ReducedTrace
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Positive

/-!
# The normal form of a positive involution on a finite-dimensional real algebra

Let `E` be a finite-dimensional real algebra with an `ℝ`-linear involution `x ↦ star x` and a
cyclic real linear functional `t`, `t (x * y) = t (y * x)`, with `0 < t (x * star x)` for every
nonzero `x`. This is the shape of `ℝ ⊗_ℚ End⁰(A)` for a polarized abelian variety `A`, with the
Rosati involution and the trace of the rational representation.

`TauCeti.exists_starAlgEquiv_prod_pi_matrix_isRosatiPositive_iff` puts `(E, star)` in normal form:
there is an isomorphism of real algebras with involution

`E ≃⋆ₐ[ℝ] ∏ᵢ M_{rᵢ}(ℝ) × ∏ⱼ M_{cⱼ}(ℂ) × ∏ₖ M_{hₖ}(ℍ)`

onto a product of real, complex and quaternionic matrix algebras with their conjugate transposes
(the transpose on the real factors). Under it, an element `s` is Rosati-positive for `t`
(`TauCeti.IsRosatiPositive t s`) exactly when every component of its image is a positive definite
Hermitian matrix; over `ℍ[ℝ]`, positive definiteness of a Hermitian matrix `g` means that
`(vᴴ g v).re > 0` for every nonzero column `v`.

The proof starts from the block decomposition `TauCeti.exists_algEquiv_prod_pi_matrix_map_star_eq`,
which carries the involution to `y ↦ g * yᴴ * g⁻¹` for a positive definite Hermitian `g` on each
block. The family of these `g` is a Rosati-positive unit of the product for the sum of the real
parts of the block traces, and conjugating by its Rosati-positive square root
(`TauCeti.IsRosatiPositive.exists_starAlgEquiv`) gives the `⋆`-algebra isomorphism. The positivity
comparison holds because Rosati-positivity is intrinsic (`StarAlgEquiv.isRosatiPositive_apply_iff`)
and is checked blockwise for the standard trace (`TauCeti.isRosatiPositive_prod_iff`,
`TauCeti.isRosatiPositive_pi_iff`, `Matrix.isRosatiPositive_iff_posDef`).

## References

* D. Mumford, *Abelian varieties*, §21, Theorem 2 and its proof.
* J. Voight, *Quaternion algebras*, v0.9.15, §8.4.5–§8.4.9 (positive involutions).
-/

public section

open Matrix
open scoped Quaternion ComplexOrder

universe u

namespace TauCeti

namespace PositiveInvolutionNormalForm

variable {nR nC nH : ℕ} (dR : Fin nR → ℕ) (dC : Fin nC → ℕ) (dH : Fin nH → ℕ)

/-- The product of the real, complex and quaternionic matrix algebras of the normal form. -/
private abbrev Blocks : Type :=
  (∀ i : Fin nR, Matrix (Fin (dR i)) (Fin (dR i)) ℝ) ×
    (∀ i : Fin nC, Matrix (Fin (dC i)) (Fin (dC i)) ℂ) ×
    (∀ i : Fin nH, Matrix (Fin (dH i)) (Fin (dH i)) ℍ[ℝ])

/-- The sum of the traces of the blocks: the real part of the trace on the real and complex blocks,
and the reduced trace of the trace on the quaternionic blocks. -/
private noncomputable def blockTrace : Blocks dR dC dH →ₗ[ℝ] ℝ :=
  (∑ i, (RCLike.reLm (K := ℝ) ∘ₗ traceLinearMap _ ℝ ℝ) ∘ₗ LinearMap.proj i).coprod
    ((∑ i, (RCLike.reLm (K := ℂ) ∘ₗ traceLinearMap _ ℝ ℂ) ∘ₗ LinearMap.proj i).coprod
      (∑ i, (QuaternionAlgebra.reducedTrace (R := ℝ) (-1) 0 (-1) ∘ₗ traceLinearMap _ ℝ ℍ[ℝ]) ∘ₗ
        LinearMap.proj i))

/-- Rosati-positivity for the block trace is positive definiteness of every block. -/
private theorem isRosatiPositive_blockTrace_iff (s : Blocks dR dC dH) :
    IsRosatiPositive (blockTrace dR dC dH) s ↔
      (∀ i, (s.1 i).PosDef) ∧ (∀ i, (s.2.1 i).PosDef) ∧
        ∀ i, (s.2.2 i).IsHermitian ∧
          ∀ v : Fin (dH i) → ℍ[ℝ], v ≠ 0 → 0 < (star v ⬝ᵥ (s.2.2 i *ᵥ v)).re := by
  simp [blockTrace, isRosatiPositive_prod_iff, isRosatiPositive_pi_iff, isRosatiPositive_iff_posDef,
    Matrix.isRosatiPositive_iff _ (QuaternionAlgebra.reducedTrace_mul_comm _ _ _),
    QuaternionAlgebra.reducedTrace_apply]

/-- The block trace is cyclic. -/
private theorem blockTrace_mul_comm (x y : Blocks dR dC dH) :
    blockTrace dR dC dH (x * y) = blockTrace dR dC dH (y * x) := by
  -- On each family of blocks, `τ ∘ trace` is cyclic because `τ` is.
  have hsum {D : Type} [Ring D] [Algebra ℝ D] (τ : D →ₗ[ℝ] ℝ)
      (hτ : ∀ a b : D, τ (a * b) = τ (b * a)) {k : ℕ} {d : Fin k → ℕ}
      (a b : ∀ i, Matrix (Fin (d i)) (Fin (d i)) D) :
      (∑ i, (τ ∘ₗ traceLinearMap _ ℝ D) ∘ₗ LinearMap.proj i) (a * b) =
        (∑ i, (τ ∘ₗ traceLinearMap _ ℝ D) ∘ₗ LinearMap.proj i) (b * a) := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.mul_apply,
      traceLinearMap_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa [Matrix.trace, map_sum] using Matrix.sum_map_mul_comm τ hτ (a i) (b i)
  simp only [blockTrace, LinearMap.coprod_apply, Prod.fst_mul, Prod.snd_mul]
  exact congrArg₂ (· + ·) (hsum _ (fun a b ↦ by rw [mul_comm]) _ _)
    (congrArg₂ (· + ·) (hsum _ (fun a b ↦ by rw [mul_comm]) _ _)
      (hsum _ (QuaternionAlgebra.reducedTrace_mul_comm _ _ _) _ _))

/-- The block trace is positive. -/
private theorem blockTrace_pos (x : Blocks dR dC dH) (hx : x ≠ 0) :
    0 < blockTrace dR dC dH (x * star x) := by
  -- On each family of blocks, the identity is Rosati-positive for `τ ∘ trace` because `τ` is
  -- positive.
  have hone {D : Type} [Ring D] [StarRing D] [Algebra ℝ D] (τ : D →ₗ[ℝ] ℝ)
      (hτ : ∀ a : D, a ≠ 0 → 0 < τ (a * star a)) {k : ℕ} (d : Fin k → ℕ) :
      IsRosatiPositive (∑ i, (τ ∘ₗ traceLinearMap _ ℝ D) ∘ₗ LinearMap.proj i)
        (1 : ∀ i, Matrix (Fin (d i)) (Fin (d i)) D) :=
    isRosatiPositive_pi_iff.mpr fun _ ↦ isRosatiPositive_one_iff.mpr fun y hy ↦ by
      simpa [star_eq_conjTranspose] using map_trace_mul_conjTranspose_self_pos τ hτ hy
  have hre {𝕜 : Type} [RCLike 𝕜] (a : 𝕜) (ha : a ≠ 0) : 0 < RCLike.reLm (a * star a) := by
    simpa [RCLike.mul_conj] using pow_pos (norm_pos_iff.mpr ha) 2
  refine isRosatiPositive_one_iff.mp (isRosatiPositive_prod_iff.mpr ⟨hone _ hre dR,
    isRosatiPositive_prod_iff.mpr ⟨hone _ hre dC, hone _ (fun a ha ↦ ?_) dH⟩⟩) x hx
  have : 0 < Quaternion.normSq a :=
    Quaternion.normSq_nonneg.lt_of_ne' (Quaternion.normSq_ne_zero.mpr ha)
  simpa [QuaternionAlgebra.reducedTrace_apply, Quaternion.self_mul_star] using this

end PositiveInvolutionNormalForm

open PositiveInvolutionNormalForm in
/-- **The normal form of a positive involution.** Let `E` be a finite-dimensional real algebra
with an `ℝ`-linear involution and a cyclic linear functional `t` with `0 < t (x * star x)` for
every nonzero `x`. Then there is an isomorphism `e` of real algebras with involution from `E` onto
a product of a family of real, a family of complex and a family of quaternionic matrix algebras,
all of positive size, with their conjugate transposes. An element `s` of `E` is Rosati-positive
for `t` exactly when every component of `e s` is a positive definite Hermitian matrix, where over
`ℍ[ℝ]` this means `0 < (star v ⬝ᵥ (M *ᵥ v)).re` for every nonzero `v`. -/
theorem exists_starAlgEquiv_prod_pi_matrix_isRosatiPositive_iff {E : Type u} [Ring E]
    [Algebra ℝ E] [Module.Finite ℝ E] [StarRing E] [StarModule ℝ E] (t : E →ₗ[ℝ] ℝ)
    (hcyc : ∀ x y : E, t (x * y) = t (y * x))
    (hpos : ∀ x : E, x ≠ 0 → 0 < t (x * star x)) :
    ∃ (nR nC nH : ℕ) (dR : Fin nR → ℕ) (dC : Fin nC → ℕ) (dH : Fin nH → ℕ),
      (∀ i, 0 < dR i) ∧ (∀ i, 0 < dC i) ∧ (∀ i, 0 < dH i) ∧
      ∃ e : E ≃⋆ₐ[ℝ]
          ((∀ i : Fin nR, Matrix (Fin (dR i)) (Fin (dR i)) ℝ) ×
            (∀ i : Fin nC, Matrix (Fin (dC i)) (Fin (dC i)) ℂ) ×
            (∀ i : Fin nH, Matrix (Fin (dH i)) (Fin (dH i)) ℍ[ℝ])),
        ∀ s : E, IsRosatiPositive t s ↔
          (∀ i, ((e s).1 i).PosDef) ∧ (∀ i, ((e s).2.1 i).PosDef) ∧
            ∀ i, ((e s).2.2 i).IsHermitian ∧
              ∀ v : Fin (dH i) → ℍ[ℝ], v ≠ 0 → 0 < (star v ⬝ᵥ ((e s).2.2 i *ᵥ v)).re := by
  obtain ⟨nR, nC, nH, dR, dC, dH, hR, hC, hH, e, hgR, hgC, hgH⟩ :=
    exists_algEquiv_prod_pi_matrix_map_star_eq t hpos
  choose gR hgR heR using hgR
  choose gC hgC heC using hgC
  choose gH hgH hgHpos heH using hgH
  -- The family `g` of block Gram matrices is a Rosati-positive unit for the block trace.
  let g : Blocks dR dC dH := (gR, gC, fun i ↦ (gH i : Matrix _ _ ℍ[ℝ]))
  have hg : IsRosatiPositive (blockTrace dR dC dH) g :=
    (isRosatiPositive_blockTrace_iff dR dC dH g).mpr ⟨hgR, hgC, fun i ↦ ⟨hgH i, hgHpos i⟩⟩
  have hgi : IsIntegral ℝ g := .of_finite ℝ g
  have hu := hg.isUnit hgi
  have hinv : (↑hu.unit⁻¹ : Blocks dR dC dH) =
      (fun i ↦ (gR i)⁻¹, fun i ↦ (gC i)⁻¹, fun i ↦ (↑(gH i)⁻¹ : Matrix _ _ ℍ[ℝ])) := by
    refine Units.inv_eq_of_mul_eq_one_right (Prod.ext (funext fun i ↦ ?_)
      (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)))
    · exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hgR i).isUnit)
    · exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (hgC i).isUnit)
    · exact Units.mul_inv (gH i)
  -- Conjugating by the square root of `g` turns `e` into a `⋆`-algebra isomorphism.
  obtain ⟨f, -⟩ := hg.exists_starAlgEquiv (g := hu.unit) (blockTrace_mul_comm dR dC dH)
    (blockTrace_pos dR dC dH) hgi e fun x ↦ by
      rw [IsUnit.unit_spec, hinv]
      refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
      · simpa [star_eq_conjTranspose] using heR i x
      · simpa [star_eq_conjTranspose] using heC i x
      · simpa [star_eq_conjTranspose] using heH i x
  refine ⟨nR, nC, nH, dR, dC, dH, hR, hC, hH, f, fun s ↦ ?_⟩
  rw [← isRosatiPositive_blockTrace_iff, f.isRosatiPositive_apply_iff hcyc hpos
    (blockTrace_mul_comm dR dC dH) (blockTrace_pos dR dC dH) (.of_finite ℝ s)]

end TauCeti
